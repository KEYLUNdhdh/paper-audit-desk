import { memo } from 'react'

// Small two-ink illustrations. The moving parts share the coordinate space
// of the objects they belong to, so their pivots stay put at every size.
const paper = 'var(--paper)'
const tint = 'var(--tint)'
const ink = 'currentColor'
const accent = 'var(--accent)'

function chip() {
  return <>
    <path strokeDasharray="1 5" d="m11 82 61 33 65-37M9 53l65-34 67 36" />
    <path fill={tint} d="M12 62 71 29l65 35-60 36Z" transform="translate(0 10)" />
    <path fill={paper} d="M12 62 71 29l65 35v7l-60 33-64-35Z" />
    <path fill={tint} d="M12 62 71 29l65 35-60 33Z" />
    <path d="M76 97v7M55 44l-9-5H29m18 10-8-4H14m17 29-10 6H8m36 1-12 7H21m75-44 8-5h16m-13 10 7-4h18m-21 35 11 6h15m-38 0 12 7h10" />
    <g className="chip-led" fill={accent}>
      <circle cx="14" cy="45" r="3"/><circle cx="120" cy="39" r="3"/><circle cx="21" cy="88" r="3"/><circle cx="137" cy="86" r="3"/>
    </g>
    <g className="chip-lift">
      <path fill={ink} d="m37 53 35-20 39 21v9L76 83 37 62Z"/>
      <path fill={paper} d="m37 53 35-20 39 21-35 20Z"/>
      <path fill={accent} d="m51 53 21-12 25 13-21 12Z"/>
      {Array.from({length:6},(_,i)=><path key={i} stroke={paper} strokeWidth="1.4" d={`M${42+i*5.5} ${59+i*3}v3 M${81+i*5} ${75-i*2.9}v3`}/>)}
    </g>
  </>
}

function strategy() {
  return <>
    <path fill={tint} stroke="none" d="M12 94 76 60l65 25-60 32Z"/>
    <g transform="matrix(1 .35 -.88 .47 67 55)">
      <rect width="72" height="72" fill={paper} />
      {Array.from({length:8},(_,i)=><rect key={i} x={(i%2)*36+(Math.floor(i/2)%2)*18} y={Math.floor(i/2)*18} width="18" height="18" stroke="none" fill={accent}/>)}
    </g>
    <g fill={paper}>
      <path d="M90 77c9-8 10-13 10-20h9c0 7 1 12 10 20Z"/>
      <circle cx="104.5" cy="51" r="10"/><rect x="94" y="60" width="21" height="5" rx="2.5"/>
      <rect x="87" y="76" width="35" height="7" rx="3"/>
    </g>
    <g className="knight-step">
      <path fill={ink} d="M44 83c0-15 22-15 22-35l-11 9-13-4 11-20 9-5-3-10c29 4 31 28 26 48l2 17Z"/>
      <path fill={paper} d="M39 83c3-16 23-17 24-36l-13 9-11-5 12-20 8-5-3-10c23 7 22 19 22 44 0 10 2 16 5 23Z"/>
      <path d="m44 49 3-2M53 36l3-1m13-10 8-4m-4 12 8-3m-4 10 7-1m-6 9h7" />
      <rect x="35" y="81" width="52" height="8" rx="3" fill={paper}/>
      <path fill={accent} d="M35 88h52l5 8H30Z"/>
    </g>
  </>
}

function routes() {
  return <>
    <path stroke="none" fill={tint} d="m8 98 38-58 39 13 40-11 16 55-47 16-45-15Z"/>
    <path fill={paper} d="m9 91 17-53 34-11 31 14 35-9 12 54-41 17-43-16Z"/>
    <path fill={tint} d="m60 27 31 14 6 62-43-16Z"/>
    <path d="m20 59 20 6 17-13 35 9 37-15M29 91l5-14-19-7m57 23 11-20 12-2 22 21" opacity=".4"/>
    <path stroke={accent} strokeWidth="3.6" d="m35 74 17-31 24 29 35-14"/>
    <path className="route-trace" stroke={paper} strokeDasharray="3 13" d="m35 74 17-31 24 29 35-14"/>
    <g fill={paper}><circle cx="35" cy="74" r="5"/><circle cx="52" cy="43" r="5"/><circle cx="76" cy="72" r="5"/></g>
    <g className="route-pin">
      <path fill={accent} d="M111 58c-4-6-16-17-16-28a16 16 0 1 1 32 0c0 11-12 22-16 28Z"/>
      <circle cx="111" cy="30" r="6" fill={paper}/>
    </g>
  </>
}

function calculator() {
  return <g transform="rotate(11 77 65)">
    <rect x="39" y="20" width="80" height="96" rx="9" fill={tint} stroke="none"/>
    <rect x="34" y="15" width="78" height="96" rx="9" fill={ink}/>
    <rect x="34" y="10" width="78" height="96" rx="9" fill={paper}/>
    <rect x="43" y="19" width="60" height="21" rx="3" fill={tint}/>
    <path strokeWidth="2.4" d="M72 25h6v5h-6v5h6m6-10h6v10h-6m1-5h5m6-5v10"/>
    {Array.from({length:11},(_,i)=><rect key={i} x={43+(i%3)*15} y={49+Math.floor(i/3)*13}
      width={i===10?25:10} height="8" rx="2" fill={i===1||i===8?tint:paper}/>)}
    <rect width="13" height="19" x="90" y="49" rx="3" fill={tint}/>
    <g className="calc-key">
      <rect width="13" height="22" x="90" y="74" rx="3" fill={accent}/>
      <path d="M94 83h5m-5 4h5" stroke={paper}/>
    </g>
  </g>
}

function quantum() {
  return <>
    <ellipse cx="76" cy="109" rx="42" ry="8" fill={tint} stroke="none"/>
    <path fill={paper} d="M69 81h12v15l22 6v6H47v-6l22-6Z"/>
    <path d="M47 102h55M75 91v5"/>
    <g className="atom-spin">
      {[0,60,120].map(angle => <g key={angle} transform={`rotate(${angle} 75 55)`}>
        <ellipse cx="75" cy="55" rx="49" ry="18" />
        <circle cx="124" cy="55" r="5" fill={accent}/>
      </g>)}
    </g>
    <circle cx="75" cy="55" r="11" fill={accent}/><path d="M69 53q1-5 6-5" stroke={paper}/>
  </>
}

function lock() {
  return <>
    <ellipse cx="80" cy="106" rx="52" ry="9" fill={tint} stroke="none"/>
    <g transform="rotate(-9 66 64)">
      <path className="shackle" fill={paper} d="M43 64V40a24 24 0 0 1 48 0v24h-10V40a14 14 0 0 0-28 0v24Z"/>
      <rect x="34" y="54" width="72" height="51" rx="8" fill={ink}/>
      <rect x="31" y="50" width="70" height="51" rx="8" fill={accent}/>
      <path d="M40 65v-6h15" stroke={paper}/>
      <path fill={paper} d="m61 88 2-11a7 7 0 1 1 7 0l2 11Z"/>
    </g>
    <g fill={paper} transform="rotate(26 110 79)">
      <path d="M106 66v39l7 4 6-7-5-4 5-5-5-5v-22Z"/>
      <circle cx="110" cy="61" r="14"/><circle cx="110" cy="58" r="5" fill={tint}/>
    </g>
  </>
}

function sort() {
  return <>
    <path fill={tint} stroke="none" d="M5 106h124l16-10H25Z"/>
    <path fill={paper} d="M8 94h120l13-8H22ZM8 94h120v8H8Z"/>
    <path fill={ink} d="m128 94 13-8v8l-13 8Z"/>
    {[36,76,116].map(x => <rect key={x} x={x-2.5} y="43" width="5" height="47" rx="2.5" fill={paper}/>)}
    {[[36,83,22],[36,70,18],[76,83,16],[36,57,13]].map(([x,y,r]) => <g key={x+'-'+y}>
      <rect x={x-r} y={y-4} width={2*r} height="11" rx="5.5" fill={r===18?tint:paper}/>
      <path d={`M${x-r+5} ${y+3}h${r*.8}`}/>
    </g>)}
    <path d="M36 33V22h79v10m-6-6 6 6 6-6" fill="none" strokeDasharray="2 5"/>
    <rect className="moving-disc" x="26" y="40" width="20" height="11" rx="5" fill={accent}/>
  </>
}

function drafting() {
  return <>
    <path d="M9 100 74 62l63 32-55 22Z" fill={tint} stroke="none"/>
    <path d="M9 95 44 19l30 90Z" fill={paper}/>
    <path d="m26 87 17-35 14 42Z" fill={tint}/>
    <path d="m37 34 6 3m-9 4 4 2m-7 4 5 3m-8 4 4 2m-7 4 6 3m-9 4 4 2m-7 4 6 3"/>
    <ellipse cx="72" cy="92" rx="55" ry="15" stroke={accent} fill="none" className="draw-arc" pathLength="100"/>
    <g className="compass">
      <path d="M87 24v-9a4 4 0 0 1 8 0v9M90 37 62 90l-2-14 24-48m9 11 35 54-3-17-26-47" fill={paper}/>
      <path d="M65 59q23 12 50-1" fill="none" strokeWidth="3.4"/>
      <circle cx="91" cy="30" r="10" fill={accent}/><circle cx="91" cy="30" r="3" fill={paper}/>
    </g>
  </>
}

const scenes: Record<string, () => React.ReactNode> = {
  ai: chip, econ: strategy, graph: routes, nt: calculator,
  code: quantum, seq: lock, alg: sort, other: drafting,
}

export default memo(function TopicFigure({ id }: { id: string }) {
  return (
    <svg className="topic-figure" viewBox="0 0 150 124" aria-hidden="true" fill="none"
      stroke="currentColor" strokeWidth="2.1" strokeLinecap="round" strokeLinejoin="round">
      {(scenes[id] ?? drafting)()}
    </svg>
  )
})
