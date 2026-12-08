// Per-tenant webhook policy hook evaluated inside sandboxed ibex-vm / ibex-aot.
// eventCode: 0 = "refund", 1 = any other event string.
// Returns packed i32: bit 0 = allow (1=true, 0=false), bits 31..1 = signed fee (0 when !allow).
function evalPolicy(tenantId: number, eventCode: number, amount: number): number {
  let allow = false;
  let fee = 0;
  if (tenantId === 0) {
    allow = amount >= 0 && amount <= 100000;
    if (allow) {
      fee = Math.floor((amount * 2) / 100) + 10;
    }
  } else if (tenantId === 1) {
    allow = eventCode !== 0 && amount <= 50000;
    if (allow) {
      fee = Math.floor((amount * 3) / 100);
    }
  } else if (tenantId === 2) {
    allow = amount > 0;
    if (allow) {
      fee = 25;
    }
  } else if (tenantId === 3) {
    allow = amount <= 10000;
    if (allow) {
      fee = 5;
    }
  }
  if (!allow) {
    return 0;
  }
  return (fee << 1) | 1;
}
