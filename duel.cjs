'use strict';
const http = require('node:http');
const fs = require('node:fs');
const path = require('node:path');
const {randomInt,randomUUID} = require('node:crypto');
const rooms = new Map();
const sizes = {scout:1, fighter:2, cruiser:3, builder:1};
const directions = [[0,1],[1,0],[0,-1],[-1,0]];
const id = p => p.r + ',' + p.c;
const coord = p => 'ABCDEFGHIJKL'[p.c] + (p.r+1);
const valid = p => p && Number.isInteger(p.r) && Number.isInteger(p.c) && p.r>=0 && p.r<12 && p.c>=0 && p.c<12;
const dist = (a,b) => Math.abs(a.r-b.r)+Math.abs(a.c-b.c);
const hull = p => Array.from({length:sizes[p.type]},(_,i)=>({
  r:p.r+i*directions[p.heading][0], c:p.c+i*directions[p.heading][1]
}));
const range = (p,cell) => Math.min(...hull(p).map(part=>dist(part,cell)));
const sight = p => p.type==='scout'?2:1;
const check = (ok,msg) => {if(!ok) throw Error(msg)};
const randomShip = type => {
  let p;
  do {
    p={type,r:randomInt(12),c:randomInt(12),heading:randomInt(4)};
  } while (!hull(p).every(valid));
  return {...p,hp:100,radar:2,burst:1,shieldCharges:1,armed:false,due:{},move:type==='fighter'?1:2,
    shots:{},incoming:{},log:[],scan:null,order:null};
};
function start(room){
  const [a,b]=room.players;
  a.ship=randomShip(a.type);
  do { b.ship=randomShip(b.type) } while (hull(b.ship).some(cell=>range(a.ship,cell)<=2));
  room.turn=1;
  room.until=Date.now()+30000;
  room.turrets=new Map();
  room.history=[];
  room.result=null;
}
function plan(room,p,input){
  const {mode,rotation,shield,targets}=input;
  check(Number.isInteger(rotation)&&Math.abs(rotation)<=2,'Недопустимый поворот.');
  check(!shield || (!p.armed && p.shieldCharges>0),'Щит недоступен.');
  let pose={r:p.r,c:p.c,heading:p.heading,type:p.type};
  const fits = anchor=>hull(anchor).every(cell=>valid(cell)&&!room.turrets.has(id(cell)));
  for(let i=0;i<Math.abs(rotation);i++){
    pose.heading=(pose.heading+Math.sign(rotation)+4)%4;
    check(fits(pose),'Нет места для поворота.');
  }
  check(['shoot','move','burst','radar','wait'].includes(mode) && Array.isArray(targets),'Выбери действие.');
  const required=mode==='wait'?0:mode==='burst'?2:1;
  check(targets.length===required && targets.every(valid),'Проверь координаты.');
  const points=targets.map(({r,c})=>({r,c}));
  if(mode==='move'){
    check(room.turn>=p.move && dist(pose,points[0])===1,'Перемещение пока недоступно.');
    Object.assign(pose,points[0]);
    check(fits(pose),'Клетка занята.');
  }
  if(mode==='burst')check(p.burst && dist(...points)===1,'Нужны две соседние цели.');
  if(mode==='radar')check(p.radar,'Радар разряжен.');
  if(mode==='shoot'||mode==='burst')check(points.every(t=>range(pose,t)>0),'Нельзя стрелять по себе.');
  return {mode,pose,targets:points,shield:!!shield};
}

function resolve(room){
  const t=room.turn;
  const ships=room.players.map(u=>u.ship);
  const orders=ships.map(p=>p.order || plan(room,p,{mode:'wait',targets:[],rotation:0}));
  const tell=(p,msg)=>{p.log.unshift({turn:t,message:msg});p.log.length=Math.min(32,p.log.length)};
  const collision=hull(orders[0].pose).some(cell=>range(orders[1].pose,cell)===0);
  const damage=[0,0];
  const recharge=(p,k)=>{p.due[k]??=t+10};
  ships.forEach((p,i)=>{
    const o=orders[i];
    p.incoming={};
    if(o.shield){p.shieldCharges--;p.armed=true}
    if(!p.order)tell(p,'Время вышло. Ход пропущен.');
    if(collision){tell(p,'Столкновение! Оба остались на месте.');return}
    const old={r:p.r,c:p.c};
    Object.assign(p,o.pose);
    if(o.mode==='move'){
      p.move=t+(p.type==='fighter'?1:2);
      tell(p,'Перемещение на '+coord(p)+'.');
      if(p.type==='builder'&&t%3===0&&!orders.some(other=>range(other.pose,old)===0)){
        room.turrets.set(id(old),{...old,owner:i});
        tell(p,'Турель установлена на '+coord(old)+'.');
      }
    }
  });
  const volley=orders.map((order,i)=>({mode:order.mode,targets:order.targets,parts:hull(ships[i]),heading:ships[i].heading}));
  ships.forEach((p,i)=>{
    const other=ships[1-i],o=orders[i];
    if(o.mode==='radar'){
      p.radar--;recharge(p,'radar');
      const row=o.targets[0].r;
      const targets=hull(other).filter(cell=>cell.r===row);
      const guns=[...room.turrets.values()].filter(g=>g.r===row);
      p.scan={row,turn:t,positions:targets.map(id),turrets:guns.map(id)};
      tell(p,'Радар, ряд '+(row+1)+': '+[...targets.map(coord),...guns.map(g=>'турель '+coord(g))].join(', ').concat(targets.length+guns.length?'': 'свободно'));
      tell(other,'Соперник проверил ряд '+(row+1)+'.');
    }
    if(o.mode!=='shoot'&&o.mode!=='burst')return;
    if(o.mode==='burst'){p.burst--;recharge(p,'burst')}
    for(const target of o.targets){
      const cell=id(target);
      const hit=range(other,target)===0;
      const gun=room.turrets.delete(cell);
      if(gun)for(const s of ships)if(s.scan)s.scan.turrets=s.scan.turrets.filter(k=>k!==cell);
      p.shots[cell]=hit||gun?'hit':'miss';
      other.incoming[cell]={hit,turn:t};
      const amount=p.type==='cruiser'?30:20;
      if(hit) damage[1-i]+=amount;
      tell(p,coord(target)+(hit?' — попадание на '+amount+' ОЗ!':gun?' — турель уничтожена.':' — мимо.'));
    }
  });
  for(const g of room.turrets.values()){
    const victim=1-g.owner;
    if(range(ships[victim],g)===1){
      damage[victim]+=20;
      tell(ships[victim],'Турель '+coord(g)+' открыла огонь.');
    }
  }
  ships.forEach((p,i)=>{
    if(damage[i]&&p.armed){p.armed=false;recharge(p,'shieldCharges');tell(p,'Щит отразил залп.');damage[i]=0}
    p.hp=Math.max(0,p.hp-damage[i]);
    if(damage[i])tell(p,'Урон станции: '+damage[i]+'.');
    if(p.scan&&t-p.scan.turn>2)p.scan=null;
    for(const [k,due] of Object.entries(p.due))if(t>=due){
      p[k]+=2;delete p.due[k];tell(p,({radar:'Радар',burst:'Рывок',shieldCharges:'Щит'})[k]+' +2 заряда.');
    }
    p.order=null;
    volley[i].health=p.hp;
  });
  room.history.push({turn:t,ships:volley,turrets:[...room.turrets.values()]});
  if(ships.some(p=>p.hp<=0))room.result=ships[0].hp===ships[1].hp?'draw':ships[0].hp>0?'first':'second';
  if(!room.result){room.turn++;room.until=Date.now()+30000}
}

function view(room,i){
  const me=room.players[i], other=room.players[1-i];
  const state={code:room.code,joined:!!other,ready:me.ready,started:!!room.turn};
  if(!room.turn)return state;
  const p=me.ship,q=other.ship;
  const {order,...own}=p;
  const enemy=hull(q).filter(cell=>room.result||range(p,cell)<=sight(p));
  const turrets=[...room.turrets.values()].filter(g=>g.owner===i||range(p,g)<=1||p.scan?.turrets.includes(id(g)))
    .map(g=>({r:g.r,c:g.c,own:g.owner===i}));
  return {...state,own,turn:room.turn,waiting:!!order,ms:Math.max(0,room.until-Date.now()),
    rival:q.type,enemy,enemyHealth:q.hp,turrets,
    outcome:room.result?(room.result==='draw'?'draw':room.result===['first','second'][i]?'win':'loss'):null,
    replay:room.result?room.history:undefined,side:i};
}
function api(data){
  const {op,code,token,type}=data;
  if(op==='create'){
    check(rooms.size<500,'Слишком много комнат.');
    let id;
    do{id=String(randomInt(100000,1000000))}while(rooms.has(id));
    const room={code:id,players:[],last:Date.now()};
    rooms.set(id,room);
    return enter(room);
  }
  const room=rooms.get(code);
  check(room,'Комната закрыта или код неверный.');
  if(op==='join'){
    check(room.players.length===1,'Оба места заняты.');
    return enter(room);
  }
  const i=room.players.findIndex(u=>u.token===token);
  check(i>=0,'Нет доступа к комнате.');
  room.last=Date.now();
  const me=room.players[i];
  if(op==='quit'){rooms.delete(code);return {closed:true}}
  if(op==='ready'){
    check(!room.turn && !me.ready && Object.hasOwn(sizes,type),'Выбери корабль.');
    me.type=type;me.ready=true;
    if(room.players.length===2&&room.players.every(u=>u.ready))start(room);
  }
  if(room.turn&&!room.result&&room.until<=Date.now())resolve(room);
  if(op==='submit' && !room.result && data.turn===room.turn && room.turn && !me.ship.order){
    me.ship.order=plan(room,me.ship,data.order);
    if(room.players.every(u=>u.ship.order))resolve(room);
  }
  return view(room,i);
}
function enter(room){
  const token=randomUUID();
  room.players.push({token,ready:false});
  return {...view(room,room.players.length-1),token};
}
module.exports={api,rooms,resolve,hull};
if(require.main===module){
  setInterval(()=>{
    for(const [code,room] of rooms){
      if(Date.now()-room.last>1800000)rooms.delete(code);
      else if(room.turn&&!room.result&&room.until<=Date.now())resolve(room);
    }
  },500);
  http.createServer(async(req,res)=>{
    res.setHeader('Cache-Control','no-store');
    if(req.method==='GET'&&['/','/railcraft.html','/index.html'].includes(req.url.split('?')[0])){
      res.setHeader('Content-Type','text/html; charset=utf-8');
      return fs.createReadStream(path.join(__dirname,'index.html')).pipe(res);
    }
    if(req.method!=='POST'||req.url!=='/duel'||req.headers['content-type']!=='application/json'){
      res.writeHead(404);return res.end();
    }
    res.setHeader('Content-Type','application/json; charset=utf-8');
    try{
      let raw='';
      for await(const chunk of req){raw+=chunk;if(raw.length>4096)throw Error('Слишком длинная команда.')}
      res.end(JSON.stringify(api(JSON.parse(raw))));
    }catch(error){res.writeHead(400);res.end(JSON.stringify({error:error.message}))}
  }).listen(8766,process.argv.includes('--lan')?'0.0.0.0':'127.0.0.1',()=>console.log('http://127.0.0.1:8766/'));
}
