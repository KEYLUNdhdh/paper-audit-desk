// An exploded view of the three sheets in the desk's mark. The surface
// is projected once, in the same coordinate system as the printed page.
const grid = Array.from({ length: 15 }, (_, i) => 2 * i / 14 - 1)
function meshLine(t: number, across: boolean) {
  return grid.map((s, i) => {
    const [u, v] = across ? [s, t] : [t, s]
    const x = 90 + 64 * u, y = 100 + 68 * v
    const z = 13 + 58 * Math.exp(-2.8 * (u * u + v * v)) + 17 * Math.sin(3 * u) * Math.cos(2 * v)
    return (i ? 'L' : 'M') + (.92 * x + .84 * y).toFixed(1) + ' ' + (.47 * (y - x) - z).toFixed(1)
  }).join(' ')
}
const wireframe = grid.flatMap(t => [meshLine(t, false), meshLine(t, true)]).join(' ')
const plane = 'matrix(.92 -.47 .84 .47 0 0)'
const outline = 'M0 0 226.32 -115.62 401.04 -17.86 174.72 97.76Z'
const edge = 'M0 0v6l174.72 97.76 226.32 -115.62v-6L174.72 97.76Z'

function Sheet({ tint = false }: { tint?: boolean }) {
  return (
    <>
      <path d={edge} fill="var(--art-edge)" />
      <path d={outline} fill={tint ? 'var(--art-tint)' : 'var(--art-paper)'} />
      <path d="M174.72 97.76v6" />
    </>
  )
}

function Check({ x, y }: { x: number, y: number }) {
  return (
    <g className="proof-check" transform={'translate(' + x + ' ' + y + ')'}>
      <circle r="14" fill="var(--art-accent)" stroke="none" />
      <path d="M-7 -3v7h13" stroke="var(--art-paper)" strokeWidth="3.2" />
    </g>
  )
}

export default function AuditIllustration({ step }: { step: number | null }) {
  return (
    <svg viewBox="0 0 560 486" fill="none" stroke="currentColor" strokeWidth="1.5"
      strokeLinecap="round" strokeLinejoin="round" data-step={step} focusable="false">
      <g transform="translate(79 158)">
        <path className="paper-shadow" d={outline} fill="var(--art-edge)" stroke="none" opacity=".48" />
        <path className="paper-guides" d="M0 0v180M226-116V58M401-18v179M175 98v178" strokeDasharray="3 6" opacity=".6" />
        <g className="sheet sheet-record">
          <Sheet />
          <g transform={plane}>
            <g className="record-review">
              <circle cx="58" cy="52" r="31" stroke="var(--art-accent)" strokeWidth="6" fill="var(--art-tint)" />
              <path d="m81 75 18 19" stroke="var(--art-accent)" strokeWidth="9" />
              <path d="M42 43h31M42 52h25M42 61h29M120 65h98M120 79h74" strokeWidth="3.4" />
              <path d="M120 40h60" strokeWidth="9" />
              <Check x={208} y={40} />
            </g>
            <path d="M20 112h206M20 127h158M20 142h186M20 157h137" strokeWidth="3.2" opacity=".6" />
            <path d="M20 181h60" strokeWidth="7" />
            {Array.from({ length: 7 }, (_, i) => (
              <circle className="record-mark" style={{ animationDelay: (120 + i * 65) + 'ms' }} key={i} cx={107 + i * 19} cy="181" r="5.5" stroke="var(--art-accent)" fill="var(--art-accent)" />
            ))}
          </g>
        </g>
        <g className="sheet sheet-compare">
          <Sheet tint />
          <g transform={plane}>
            {[16, 138].map(x => (
              <g className="compare-page" key={x} transform={'translate(' + x + ' 106)'}>
                <rect width="92" height="84" rx="4" fill="var(--art-paper)" />
                <g className="compare-extra">
                  <path d="M0 4v-83q0-4 4-4h84q4 0 4 4V4" fill="var(--art-paper)" />
                  <path d="M13 -64h33" strokeWidth="7" />
                  <path d="M13 -43h56M13 -32h66M13 -21h62" strokeWidth="3" />
                  <Check x={70} y={-63} />
                </g>
                <path d="M12 15h30M12 28h65M12 40h56M12 52h68M12 64h48" strokeWidth="3" />
              </g>
            ))}
            <path className="equivalent-sign" d="M116 145h14M116 154h14" strokeWidth="3.5" />
          </g>
        </g>
        <g className="sheet sheet-proof">
          <Sheet />
          <g transform={plane}>
            <path d="M16 19h214M16 182h214M166 35v128" opacity=".55" />
            <path d="M23 154h125M34 165V32" />
            <path d="M25 42h120v120H25zM62 42v120M100 42v120M25 78h120M25 116h120" opacity=".24" strokeDasharray="3 6" />
            <path d="M184 45h39" strokeWidth="8" />
            <path d="M184 66h39M184 78h34M184 90h40M184 102h25" strokeWidth="3" />
            <Check x={202} y={141} />
          </g>
          <path className="proof-mesh" pathLength="1" d={wireframe} stroke="var(--art-accent)" strokeWidth="1.15" />
        </g>
      </g>
    </svg>
  )
}
