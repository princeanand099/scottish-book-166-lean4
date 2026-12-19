# External Axioms

This repository introduces **zero custom axioms** and uses **zero `sorry`** (outside the locked challenge stub in `comparator/Challenge.lean`).

Every audited theorem depends strictly on Lean 4's three standard axioms:

- `propext`
- `Classical.choice`
- `Quot.sound`

## Local Verification

```bash
lake env lean ScottishBook166/AuditAxioms.lean
lake comparator
```
