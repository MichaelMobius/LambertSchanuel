/-!
# Arithmetic kernels (core Lean 4, no Mathlib)

Machine-checked integer lemmas used in the paper.

* `H_arith`: arithmetic step of Theorem H(i). From `q * N^q = 1` with `q = a/b` in
  lowest terms one gets `N^a * a^b = b^b`; this forces `a = 1` and `N = b^b`.
* `gs_rational_part`: rational step of Remark 4.4′. If `x = a/b` (lowest terms)
  satisfies `x^x = N`, then `a^a = N^b * b^a`; this forces `b = 1`.
* `H_arith_converse`: `N = m^m` gives a solution with `a = 1`, `b = m`.

The passage from the real/complex equations to these integer identities
needs `Real.rpow` (Mathlib) and is stated in `Statements.lean`.
-/

/-- Theorem H(i), arithmetic kernel. -/
theorem H_arith {N a b : Nat} (hb : 0 < b) (hcop : Nat.Coprime a b)
    (h : N ^ a * a ^ b = b ^ b) : a = 1 ∧ N = b ^ b := by
  have hdvd : a ^ b ∣ b ^ b := ⟨N ^ a, by rw [← h, Nat.mul_comm]⟩
  have hc : Nat.Coprime (a ^ b) (b ^ b) := Nat.Coprime.pow b b hcop
  have h1 : a ^ b = 1 := Nat.Coprime.eq_one_of_dvd hc hdvd
  have ha : a = 1 := by
    rcases Nat.pow_eq_one.mp h1 with h | h
    · exact h
    · omega
  subst ha
  refine ⟨rfl, ?_⟩
  simpa [Nat.pow_one, Nat.one_pow, Nat.mul_one] using h

/-- Converse of `H_arith`: `N = m^m` satisfies the identity with `a = 1`, `b = m`. -/
theorem H_arith_converse (m : Nat) : (m ^ m) ^ 1 * 1 ^ m = m ^ m := by
  simp [Nat.pow_one, Nat.one_pow, Nat.mul_one]

/-- Remark 4.4′, rational part: a positive rational `a/b` in lowest terms with
`(a/b)^(a/b) = N` is an integer, because `a^a = N^b * b^a` forces `b = 1`. -/
theorem gs_rational_part {N a b : Nat} (ha : 0 < a) (hcop : Nat.Coprime a b)
    (h : a ^ a = N ^ b * b ^ a) : b = 1 := by
  have hdvd : b ^ a ∣ a ^ a := ⟨N ^ b, by rw [h, Nat.mul_comm]⟩
  have hc : Nat.Coprime (b ^ a) (a ^ a) := Nat.Coprime.pow a a (Nat.Coprime.symm hcop)
  have h1 : b ^ a = 1 := Nat.Coprime.eq_one_of_dvd hc hdvd
  rcases Nat.pow_eq_one.mp h1 with h | h
  · exact h
  · omega

/-- Sanity checks matching the table of the paper (`x_N ∈ ℕ` exactly for `N = m^m`). -/
example : (2:Nat) ^ 2 = 4 := rfl
example : (3:Nat) ^ 3 = 27 := rfl
example : (4:Nat) ^ 4 = 256 := rfl
example : (5:Nat) ^ 5 = 3125 := rfl
