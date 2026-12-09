module

public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Separation.Connected
import TauCeti.Topology.Algebra.Group.Generation.PadicCharacter
public import TauCeti.Topology.Algebra.Group.Generation.ModKer
public import Lib.Speed

/-!
# Open subgroups, a tube lemma, and procyclic images of ℓ-adic characters

This file collects auxiliary facts from topology and algebra. It characterises congruence modulo a
principal ideal `(a)` by divisibility of the difference by `a`.

## Main results

* `New.exists_openNormalSubgroup_apply_eq`: a continuous map on a product of a compact
  topological group and a compact space is constant in the first variable on some open
  normal subgroup, when the target is discrete.
* `IsCompact.eventually_forall_mem`: a form of the tube lemma for a jointly continuous map of two
  variables, with the continuity hypothesis discharged by `fun_prop` by default.
* `New.Selmer.exists_procyclic_generator`: a continuous character of a compact group with values in
  1 + 4ℤ_ℓ has procyclic image.
* `New.Selmer.exists_isGeneratorModKer`: for such a character of a profinite group, an element
  generates the group modulo the kernel (Tau Ceti's `MonoidHom.IsGeneratorModKer`).
-/

@[expose] public section

open Set Topology in
/-- The image of a closed discrete set under a closed map is discrete. -/
lemma New.isDiscrete_image_of_isClosedMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {S : Set X} (hS : IsDiscrete S) (h_closed : IsClosed S) (hf : IsClosedMap f) :
    IsDiscrete (f '' S) := by
  -- Each subset of the image is the image of a closed subset of S.
  refine isDiscrete_iff_forall_mem_exists_isClosed.2 fun t ht ↦ ⟨t, ?_, inter_eq_left.2 ht⟩
  rw [← inter_eq_right.mpr ht, ← image_inter_preimage]
  exact hf _ (isClosed_of_subset_discrete_closed inter_subset_left hS h_closed)

/-! ## Open subgroups, a tube lemma, and congruence modulo a principal ideal -/

/-- The subgroup U of G is an open subset of G. -/
@[to_additive /-- The additive subgroup U of G is an open subset of G. -/]
protected abbrev Subgroup.IsOpen {G : Type*} [Group G] [TopologicalSpace G] (U : Subgroup G) :
    Prop := IsOpen (X := G) U

/-- Tube lemma for a jointly continuous f: if W is a neighbourhood of f(x₀, y) for each y in a
compact set K, then f(x, y) ∈ W for all y in K and all x near x₀. -/
lemma IsCompact.eventually_forall_mem {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {K : Set Y} {x₀ : X} (hK : IsCompact K) (f : X → Y → Z) (W : Set Z)
    (h_nhds : ∀ y ∈ K, W ∈ nhds (f x₀ y)) (hf : Continuous f.uncurry := by fun_prop) :
    ∀ᶠ x : X in nhds x₀, ∀ y ∈ K, f x y ∈ W :=
  hK.eventually_forall_of_forall_eventually fun y hy ↦ hf.continuousAt (h_nhds y hy)

/-- For a compact topological group `Γ`, a compact space `Y`, and a discrete space `X`,
a continuous map `f : Γ × Y → X` satisfies `f (u, y) = f (1, y)` for all `y` on some open
normal subgroup of `Γ`. -/
lemma New.exists_openNormalSubgroup_apply_eq {Γ Y X : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] [TopologicalSpace Y]
    [CompactSpace Y] [TopologicalSpace X] [DiscreteTopology X] {f : Γ × Y → X} (hf : Continuous f) :
    ∃ U : OpenNormalSubgroup Γ, ∀ u ∈ U, ∀ y : Y, f (u, y) = f (1, y) := by
  -- Project the clopen set of failures to `Γ`. The projection is open and, since `Y` is compact,
  -- closed, so its complement is a clopen neighbourhood of `1`.
  have h_bad : IsClopen {p : Γ × Y | f p ≠ f (1, p.snd)} :=
    (isClopen_discrete {x : X × X | x.fst ≠ x.snd}).preimage (hf.prodMk (by fun_prop))
  have h_good : IsClopen (Prod.fst '' {p : Γ × Y | f p ≠ f (1, p.snd)})ᶜ :=
    ⟨(isOpenMap_fst _ h_bad.isOpen).isClosed_compl,
      (isClosedMap_fst_of_compactSpace _ h_bad.isClosed).isOpen_compl⟩
  simpa [Set.subset_def] using
    IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one h_good (by simp)

/-- Two elements x and y have the same class modulo the principal ideal (a) if and only if a divides
x − y. -/
lemma Ideal.mk_span_eq_iff_dvd_sub {R : Type*} [CommRing R] {a x y : R} :
    Quotient.mk (span {a}) x = Quotient.mk (span {a}) y ↔ a ∣ x - y :=
  Quotient.eq.trans mem_span_singleton

/-! ## Procyclic images of ℓ-adic characters of compact groups -/

section ProcyclicImage

open PadicInt Filter Subgroup ZMod Nat Units

variable {Γ : Type*} [Group Γ]

variable [TopologicalSpace Γ]

private lemma exists_isGeneratorModKer_of_four_dvd {ℓ : ℕ} [Fact ℓ.Prime] [CompactSpace Γ]
    (κ : Γ →* ℤ_[ℓ]ˣ) (hκ : Continuous κ) (hκ_four : ∀ g : Γ, 4 ∣ (κ g).val - 1) :
    ∃ γ : Γ, κ.IsGeneratorModKer γ := by
  refine MonoidHom.exists_isGeneratorModKer κ hκ ?_
  rintro rfl
  refine Or.inl fun ⟨g, hg⟩ ↦
    TauCeti.neg_one_notMem_unitsPrincipal (p := 2) (f := 2) (by decide) ?_
  rw [← hg, TauCeti.mem_unitsPrincipal_iff]
  simpa only [Nat.cast_ofNat, show (2 : ℤ_[2]) ^ 2 = 4 by norm_num] using hκ_four g

/-- Let ℓ be a prime and κ a continuous homomorphism from a compact group Γ to ℤ_ℓ^× with values in
1 + 4ℤ_ℓ (for odd ℓ this is no condition, as 4 is a unit of ℤ_ℓ; for ℓ = 2 it keeps κ away from
−1). Then κ has procyclic image: for some γ, every open subgroup S that contains γ and ker κ is all
of Γ. -/
lemma New.Selmer.exists_procyclic_generator {ℓ : ℕ} [Fact ℓ.Prime] [CompactSpace Γ]
    (κ : Γ →* ℤ_[ℓ]ˣ) (hκ : Continuous κ)
    (hκ_four : ∀ g : Γ, 4 ∣ (κ g).val - 1) :
    ∃ γ : Γ, ∀ S : Subgroup Γ, κ.ker ≤ S → S.IsOpen → γ ∈ S → ∀ g : Γ, g ∈ S := by
  obtain ⟨γ, hγ⟩ := exists_isGeneratorModKer_of_four_dvd κ hκ hκ_four
  refine ⟨γ, fun S S_ker S_open hγS g ↦ ?_⟩
  let H : Subgroup κ.range := S.map κ.rangeRestrict
  have hf : Continuous κ.rangeRestrict := continuous_induced_rng.2 hκ
  have hS : (S : Set Γ) = κ.rangeRestrict ⁻¹' (H : Set κ.range) :=
    congrArg SetLike.coe (comap_map_eq_self (f := κ.rangeRestrict)
      (by rw [MonoidHom.ker_rangeRestrict]; exact S_ker)).symm
  have hcompl : κ.rangeRestrict '' (S : Set Γ)ᶜ = (H : Set κ.range)ᶜ := by
    rw [hS, ← Set.preimage_compl, Set.image_preimage_eq _ κ.rangeRestrict_surjective]
  have hH_open : IsOpen (H : Set κ.range) :=
    isClosed_compl_iff.1 <| hcompl ▸ (S_open.isClosed_compl.isCompact.image hf).isClosed
  have hS_closed : IsClosed (S : Set Γ) := hS ▸ (H.isClosed_of_isOpen hH_open).preimage hf
  rw [hγ.eq_top hS_closed S_ker hγS]
  exact mem_top g

/-- A profinite group has a generator modulo the kernel of a continuous character with values in
1 + 4ℤ_ℓ. -/
lemma New.Selmer.exists_isGeneratorModKer {ℓ : ℕ} [Fact ℓ.Prime] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [TotallyDisconnectedSpace Γ]
    {κ : Γ →* ℤ_[ℓ]ˣ} (hκ : Continuous κ) (hκ_four : ∀ g : Γ, 4 ∣ (κ g).val - 1) :
    ∃ γ : Γ, κ.IsGeneratorModKer γ :=
  exists_isGeneratorModKer_of_four_dvd κ hκ hκ_four

end ProcyclicImage
