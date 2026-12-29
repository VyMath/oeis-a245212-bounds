# Reproducibility Guide

## 1. Clean-Room Lean 4 Verification (Part I: Theorems A–E)
```bash
git clone https://github.com/Vvynot/oeis-a245212-bounds.git
cd oeis-a245212-bounds/lean
lake exe cache get
lake build MathProof.OEISA245212
lake env lean --stdin << 'LEAN'
import MathProof.OEISA245212
#print axioms OEISA245212.no_solution_omega_le_two
#print axioms OEISA245212.no_solution_two_pow_mul_odd_squarefree
#print axioms OEISA245212.v2_le_two_mul_odd_prime_sub_one
#print axioms OEISA245212.prime_pow_dvd_g_sub_sigma
LEAN
```

## 2. Zero-Float C++/GMP Full Suite (~60s on 4 threads) & Python Verifier (~35s)
```bash
cd ../scripts
g++ -O3 -fopenmp -Wall -Wextra -std=c++17 prove_a245212.cpp -o prove_a245212 -lgmp -lgmpxx
OMP_NUM_THREADS=4 ./prove_a245212 > proof_master.log
python3 verify.py
```

## 3. Checksum Verification
```bash
cd ..
sha256sum -c SHA256SUMS
```
