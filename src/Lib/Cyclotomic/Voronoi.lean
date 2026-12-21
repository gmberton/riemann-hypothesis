module

public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.Multiplicity
import TauCeti.NumberTheory.Bernoulli.Polynomials
public import TauCeti.NumberTheory.DirichletCharacter.GroupDeterminant
import TauCeti.NumberTheory.DirichletCharacter.Voronoi.StickelbergerProperty
public import Lib.Speed

/-!
# A small nonzero integer in all Stickelberger ideals via Voronoi's congruence

The analytic input to the bound for the odd part of Ш: one nonzero integer X of controlled size
that, times c ^ (e + 1) - 1, lies in all the Stickelberger ideals for N and e.

* `New.OddPart.IsStickelbergerBound`: the two properties required of X, as a structure.
* `New.OddPart.exists_isStickelbergerBound`: such an X exists with X ≤ 2 ^ (N + e + 3) ^ 6, for
  e ≥ 1.

The idea: `New.OddPart.exists_isStickelbergerBound` delegates to Tau Ceti's
`TauCeti.exists_hasStickelbergerProperty`, which builds the bounded witness from the Bernoulli
group determinant (`TauCeti.bernoulliGroupDet`) and the twisted Voronoi congruence
(`DirichletCharacter.dvd_mul_sum_primorialBernoulli_sub_floor_sum`). The file also states the
progression power-sum congruence `New.OddPart.sq_dvd_primorial_mul_sum_pow_sub` for Tau Ceti's
primorial-scaled Bernoulli values `TauCeti.primorialBernoulli`.

## Relation to the literature

Known result: Voronoi's congruence for twisted power sums and the trivial zeros of Dirichlet
L-functions. Here the congruence is twisted by a possibly imprimitive character and stated for power
sums. One non-zero integer with an explicit size bound has the following property. For c ≡ 1 mod N,
(c ^ (e + 1) - 1) X is congruent, modulo every m prime to c, to 2 w times the twisted Stickelberger
sum, where w does not depend on m. This holds for every character ψ with ψ(-1) = -(-1) ^ e and
values in a domain of characteristic 0. In addition, for every prime l, some c ≡ 1 mod N prime to l
has (c ^ e - 1) (c ^ (e + 1) - 1) ∣ X. Source: K. Ireland, M. Rosen, A Classical Introduction to
Modern Number Theory, 2nd ed. 1990; for the untwisted statement also M. Eberl, Kummer's congruence,
Archive of Formal Proofs 2024, theory `Voronoi_Congruence`, theorem `voronoi_congruence` (after
H. Cohen, Number Theory II, Prop. 9.5.20). There, for even k ≥ 2, n > 0, a prime to n, and the
Bernoulli number B_k written in lowest terms as N_k / D_k, (a^k − 1) N_k ≡ k a^(k−1) D_k ·
∑_{m=1}^{n−1} m^(k−1) ⌊m a / n⌋ mod n, whereas Tau Ceti's
`DirichletCharacter.dvd_mul_sum_primorialBernoulli_sub_floor_sum` is twisted by a character χ
mod N and uses the primorial-scaled values `TauCeti.primorialBernoulli`.
-/

@[expose] public section

open Finset DirichletCharacter Nat Polynomial NeZero ZMod

/-- If `a ≡ 1 [MOD b]`, then `a` and `b` are coprime. -/
lemma Nat.ModEq.coprime_of_modEq_one {a b : ℕ} (h : a ≡ 1 [MOD b]) : a.Coprime b := by
  simpa using h.gcd_eq

namespace New.OddPart

variable (N e : ℕ) [NeZero N]

/-- Power sums along an arithmetic progression, scaled by `P_{e+2} * (e + 2)`, where
`P_{e+2} = primorial (e + 2)`. For `a : ZMod N`, let
`β = TauCeti.primorialBernoulli N (e + 1) a = P_{e+2} N ^ (e + 1) B_{e+1}(a / N)`. Then for every
`u`, `P_{e+2} (e + 2) ∑_{i<u} (a + i N) ^ (e + 1) ≡ (e + 2) β u` modulo `u²`. -/
theorem sq_dvd_primorial_mul_sum_pow_sub (a : ZMod N) (u : ℕ) :
    (u : ℤ) ^ 2 ∣
      primorial (e + 2) * (e + 2) * ∑ i ∈ range u, ((a.val : ℤ) + i * N) ^ (e + 1) -
        (e + 2) * TauCeti.primorialBernoulli N (e + 1) a * u := by
  have hN : N ≠ 0 := ne N
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (z : ℚ) = primorial (e + 2) * (N : ℚ) ^ (e + 1) *
      ∑ j ∈ range (e + 1), ((e + 2).choose (j + 2) : ℚ) *
        (Polynomial.bernoulli (e - j)).eval ((a.val : ℚ) / N) * (u : ℚ) ^ j := by
    rw [mul_sum]
    refine (Int.castRingHom ℚ).range.sum_mem fun j _ ↦ ?_
    set l := e - j
    obtain ⟨d, hd⟩ := primorial_dvd_primorial (show l + 1 ≤ e + 2 by omega)
    obtain ⟨b, hb⟩ := TauCeti.exists_intCast_eq_primorial_mul_pow_mul_bernoulli_eval l hN a.val
    refine ⟨(d : ℤ) * (N : ℤ) ^ (e + 1 - l) * (e + 2).choose (j + 2) * b * (u : ℤ) ^ j, ?_⟩
    have hpow : (N : ℚ) ^ (e + 1 - l) * N ^ l = N ^ (e + 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hd, Nat.cast_mul,
      hb]
    linear_combination ((d : ℚ) * primorial (l + 1) * ((e + 2).choose (j + 2) : ℚ) *
      (Polynomial.bernoulli l).eval ((a.val : ℚ) / N) * (u : ℚ) ^ j) * hpow
  refine ⟨z, Int.cast_injective (α := ℚ) ?_⟩
  have hterm (i : ℕ) : ((a.val : ℚ) + i * N) ^ (e + 1) =
      (N : ℚ) ^ (e + 1) * ((a.val : ℚ) / N + i) ^ (e + 1) := by
    rw [← mul_pow, mul_add, mul_div_cancel₀ _ hNq, mul_comm (N : ℚ)]
  have hfaul : ((e : ℚ) + 2) * ∑ i ∈ range u, ((a.val : ℚ) / N + i) ^ (e + 1) =
      (Polynomial.bernoulli (e + 2)).eval ((a.val : ℚ) / N + u) -
        (Polynomial.bernoulli (e + 2)).eval ((a.val : ℚ) / N) := by
    have h := TauCeti.succ_mul_sum_range_add_pow_eq_bernoulli_sub (e + 1) u ((a.val : ℚ) / N)
    push_cast at h
    linear_combination h
  have htaylor := Polynomial.bernoulli_eval_add_eq_sum (e + 2) ((a.val : ℚ) / N) u
  rw [sum_range_succ', sum_range_succ'] at htaylor
  have hpow2 (j : ℕ) (c : ℚ) : c * (u : ℚ) ^ (j + 2) = (u : ℚ) ^ 2 * (c * (u : ℚ) ^ j) := by
    rw [pow_add]; ring
  have hsub1 : e + 2 - 1 = e + 1 := rfl
  simp only [Nat.choose_zero_right, Nat.sub_zero, pow_zero, Nat.cast_one, one_mul, mul_one,
    zero_add, Nat.choose_one_right, hsub1, pow_one, Nat.add_sub_add_right, hpow2, ← mul_sum,
    Nat.cast_add, Nat.cast_ofNat] at htaylor
  have hpb : (TauCeti.primorialBernoulli N (e + 1) a : ℚ) =
      primorial (e + 2) * (N : ℚ) ^ (e + 1) *
        (Polynomial.bernoulli (e + 1)).eval ((a.val : ℚ) / N) :=
    TauCeti.intCast_primorialBernoulli N (e + 1) a
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_sum, Int.cast_add, Int.cast_natCast,
    Int.cast_ofNat, hpb, hterm, ← mul_sum, hz]
  linear_combination primorial (e + 2) * (N : ℚ) ^ (e + 1) * (hfaul + htaylor)

/-- The Stickelberger property of `X` for `N` and `e`: a divisibility for each prime, and a
congruence for the Stickelberger sums. -/
structure IsStickelbergerBound (X : ℕ) : Prop where
  /-- For every prime `l`, some `c ≡ 1 mod N` prime to `l` has
  `(c ^ e - 1) (c ^ (e + 1) - 1) ∣ X`. -/
  exists_modEq_one_coprime_dvd {l : ℕ} (hl : l.Prime) :
    ∃ c : ℕ, c ≡ 1 [MOD N] ∧ l.Coprime c ∧ (c ^ e - 1) * (c ^ (e + 1) - 1) ∣ X
  /-- Let `c ≡ 1 mod N`, and let `ψ` be a character mod `N` with values in a domain `O` of
  characteristic `0` and `ψ(-1) = -(-1) ^ e`. Then some `w` in `O`, the same for every `m`, has
  `(c ^ (e + 1) - 1) X ≡ 2 w ∑ ⌊c a / (N m)⌋ a ^ e ψ(a)` modulo `m` for all `m ≥ 1` prime to `c`,
  the sum over `0 ≤ a < N m`. -/
  exists_natCast_dvd_sub_mul_sum {c : ℕ} (hc : c ≡ 1 [MOD N]) (O : Type) [CommRing O] [IsDomain O]
    [CharZero O] (ψ : DirichletCharacter O N) (hψ : ψ (-1) = -(-1) ^ e) :
    ∃ w : O, ∀ (m : ℕ) [NeZero m], m.Coprime c →
      (m : O) ∣
        (c ^ (e + 1) - 1) * X - 2 * w * ∑ a ∈ range (N * m), ↑(c * a / (N * m)) * (a ^ e * ψ a)

/-- For `N, e ≥ 1` there is an integer `1 ≤ X ≤ 2^{(N+e+3)^6}` with the Stickelberger property
`New.OddPart.IsStickelbergerBound N e X`, namely a divisibility condition for each prime together
with a congruence for the Stickelberger sums. It delegates to
`TauCeti.exists_hasStickelbergerProperty`, which builds the witness from the Bernoulli group
determinant and the twisted Voronoi congruence.

This is a finite-level analogue of the interpolation property of Kubota–Leopoldt ℓ-adic L-functions
at negative integers; no ℓ-adic L-function appears, and the interpolation formula itself is not
asserted. -/
lemma exists_isStickelbergerBound (he : e ≠ 0) :
    ∃ X ≠ (0 : ℕ), X ≤ 2 ^ (N + e + 3) ^ 6 ∧ IsStickelbergerBound N e X := by
  obtain ⟨X, hX_pos, hX_le, hX⟩ := TauCeti.exists_hasStickelbergerProperty.{0} N he
  refine ⟨X, hX_pos.ne', hX_le, fun {l} hl ↦ ?_, fun {c} hc O _ _ _ ψ hψ ↦ ?_⟩
  · obtain ⟨c, hcN, hcl, hdvd⟩ := hX.exists_modEq_one_coprime_dvd hl
    exact ⟨c, hcN, hcl.symm, hdvd⟩
  · obtain ⟨w, hw⟩ := hX.exists_dvd_sub_mul_floor_sum hc ψ hψ
    refine ⟨w, fun m _ hm ↦ ?_⟩
    have hsum : ∑ a ∈ range (N * m), ψ a * (a : O) ^ e * (c * a / (N * m) : ℕ) =
        ∑ a ∈ range (N * m), (c * a / (N * m) : ℕ) * ((a : O) ^ e * ψ a) :=
      sum_congr rfl fun a _ ↦ by ring
    rw [← hsum]
    exact hw m hm

end New.OddPart
