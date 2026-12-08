const _decision = { dax: 0.0, day: 0.0, bonus: 0 };

function onTick(
  tick: number,
  q0: number,
  q1: number,
  q2: number,
  q3: number,
  hashU32: number,
): { dax: number; day: number; bonus: number } {
  const bonus = (q0 > q3 ? q0 - q3 : q3 - q0) + (q1 > q2 ? q1 - q2 : q2 - q1);
  _decision.bonus = bonus;
  if (tick % 10 === 0) {
    _decision.dax = q0 > q1 ? 0.5 : -0.5;
    _decision.day = q2 > q3 ? 0.25 : -0.25;
  } else {
    _decision.dax = 0.0;
    _decision.day = 0.0;
  }
  return _decision;
}
