import Hilbert16.Blueprint.CoupledPackets
/-
Root band of a coupled prefix.

At the first band the only piece index is the band itself. The coupled
domain is the room below its side, both coupled interiors are that room,
and the cover clause is the closed interior. There is no earlier join.
Source: 03-separation.tex:114–120,270–294.
-/
namespace Hilbert16.RootTargets

open Set
open Hilbert16.Blueprint

/-- A first-band index admits no strictly earlier band. -/
theorem not_lt_root {m : ℕ} {j p : Fin m} (hp : p.val = 0) : ¬ j < p := by
  intro hj
  have hjv : j.val < p.val := hj
  omega

/-- The only index at most a first-band index is that index. -/
theorem eq_of_le_root {m : ℕ} {j p : Fin m} (hp : p.val = 0) (hj : j ≤ p) : j = p := by
  apply Fin.ext
  have hjv : j.val ≤ p.val := hj
  omega

/-- No normalization exponent is selected before the first band. -/
theorem root_normalization_exponent {m : ℕ} {j p : Fin m} (hp : p.val = 0)
    (ell : Space m) (l : Fin m) :
    (if j ≤ l ∧ l < p then ell l else (0 : ℝ)) = 0 := by
  by_cases h : j ≤ l ∧ l < p
  · exact absurd h.2 (not_lt_root hp)
  · simp [h]

/-- The zero prefix contributes nothing to the side-weight budget. -/
theorem root_normalization_dominance {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (ell : Space m)
    (hzero : ∀ i, ell i = 0) :
    2 + (∑ i : Fin m, |ell i|) ≤ G.sideWeight := by
  have hsum : ∑ i : Fin m, |ell i| = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hzero i, abs_zero]
  rw [hsum]
  simpa using G.sideWeight_large

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- At the first band the coupled domain is the room strictly below its side. -/
theorem coupledDomain_eq_below_side (G : AngularGeometry P) (sign : Bool)
    {p : Fin m} (hp : p.val = 0) :
    coupledDomain G sign p =
      {z ∈ (G.room sign p).domain |
        signedHeight sign z < (G.room sign p).side z.re} := by
  ext z
  constructor
  · rintro ⟨j, hj, hzdom, hheight⟩
    have heq : j = p := eq_of_le_root hp hj
    subst heq
    rw [ite_eq_right (not_lt_root (j := j) hp)] at hheight
    exact ⟨hzdom, hheight⟩
  · rintro ⟨hzdom, hheight⟩
    refine ⟨p, le_rfl, hzdom, ?_⟩
    rw [ite_eq_right (not_lt_root (j := p) hp)]
    exact hheight

/-- The closed first-band interior is the whole room. -/
theorem coupledClosedInterior_root_eq_domain (G : AngularGeometry P) (sign : Bool)
    {p : Fin m} (hp : p.val = 0) :
    coupledClosedInterior G sign p p = (G.room sign p).domain := by
  ext z
  constructor
  · intro hz
    exact hz.1
  · intro hz
    refine ⟨hz, ?_, ?_⟩
    · intro h
      have : p.val = 0 := hp
      omega
    · intro h
      exact (not_lt_root hp h).elim

/-- The open first-band interior is the whole room. -/
theorem coupledInterior_root_eq_domain (G : AngularGeometry P) (sign : Bool)
    {p : Fin m} (hp : p.val = 0) :
    coupledInterior G sign p p = (G.room sign p).domain := by
  ext z
  constructor
  · intro hz
    exact hz.1
  · intro hz
    refine ⟨hz, ?_, ?_⟩
    · intro h
      have : p.val = 0 := hp
      omega
    · intro h
      exact (not_lt_root hp h).elim

/-- Every first-band coupled point lies in the closed interior. -/
theorem root_mem_closedInterior_of_coupled (G : AngularGeometry P) (sign : Bool)
    {p : Fin m} (hp : p.val = 0) {z : ℂ} (hz : z ∈ coupledDomain G sign p) :
    z ∈ coupledClosedInterior G sign p p := by
  rw [coupledClosedInterior_root_eq_domain G sign hp]
  rw [coupledDomain_eq_below_side G sign hp] at hz
  exact hz.1

/-- The first-band cover uses only the closed interior of the root piece. -/
theorem root_coupled_cover (G : AngularGeometry P) (sign : Bool)
    {p : Fin m} (hp : p.val = 0) {z : ℂ} (hz : z ∈ coupledDomain G sign p) :
    (∃ j : Fin m, j ≤ p ∧ z ∈ coupledClosedInterior G sign j p) ∨
      ∃ j : Fin m, j < p ∧ z ∈ (G.room sign j).collar :=
  Or.inl ⟨p, le_rfl, root_mem_closedInterior_of_coupled G sign hp hz⟩

/-- The first-band coupled domain is open. -/
theorem isOpen_coupledDomain_root (G : AngularGeometry P) (sign : Bool)
    {p : Fin m} (hp : p.val = 0) : IsOpen (coupledDomain G sign p) := by
  rw [coupledDomain_eq_below_side G sign hp]
  have hheight : Continuous (signedHeight sign) :=
    continuous_const.mul Complex.continuous_im
  have hroom : IsOpen (G.room sign p).domain :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt ((G.room sign p).continuous_lower.comp Complex.continuous_re) hheight).inter
        (isOpen_lt hheight ((G.room sign p).continuous_upper.comp Complex.continuous_re)))
  exact hroom.inter
    (isOpen_lt hheight ((G.room sign p).continuous_side.comp Complex.continuous_re))

end Hilbert16.RootTargets
