import Mathlib.Topology.Separation.Hausdorff
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
/-!
# Disjoint isolating neighborhoods of finitely many cycles

Uniqueness separates distinct periodic orbit images. Compactness then supplies disjoint open
neighborhoods, which can be restricted to the isolating regions and the spatial square.
-/

noncomputable section

namespace Hilbert16.Rotation

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Two periodic orbit images that meet coincide, by uniqueness after shifting their time origins. -/
theorem periodic_orbits_eq_of_inter_nonempty {V : PolynomialVectorField} {C D : Set Plane}
    (hC : IsPeriodicOrbit V C) (hD : IsPeriodicOrbit V D) (hCD : (C ∩ D).Nonempty) : C = D := by
  obtain ⟨z, T, hz, hT, hzperiod, hznc, rfl⟩ := hC
  obtain ⟨w, R, hw, hR, hwperiod, hwnc, rfl⟩ := hD
  obtain ⟨x, ⟨s, rfl⟩, ⟨t, ht⟩⟩ := hCD
  have hshift {q : ℝ → Plane} (hq : IsSolution V q) (a : ℝ) :
      IsSolution V (fun r => q (r + a)) := by
    intro r
    simpa [Function.comp_def] using
      (hq (r + a)).scomp r ((hasDerivAt_id r).add_const a)
  have hsmooth : ContDiff ℝ 1 V.toFun :=
    (Hilbert16.Flows.PolynomialVectorField.contDiff V).of_le (by norm_num)
  have heq : (fun r => z (r + s)) = fun r => w (r + t) :=
    Hilbert16.Flows.IsSolution.eq_of_eq hsmooth (hshift hz s) (hshift hw t)
      (t₀ := 0) (by simpa using ht.symm)
  ext y
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨r - s + t, ?_⟩
    simpa only [sub_add_cancel] using (congrFun heq (r - s)).symm
  · rintro ⟨r, rfl⟩
    refine ⟨r - t + s, ?_⟩
    simpa only [sub_add_cancel] using congrFun heq (r - t)

/-- Distinct periodic orbit images of a polynomial field are disjoint. -/
theorem periodic_orbits_disjoint {V : PolynomialVectorField} {C D : Set Plane}
    (hC : IsPeriodicOrbit V C) (hD : IsPeriodicOrbit V D) (hCD : C ≠ D) : Disjoint C D := by
  apply Set.disjoint_left.mpr
  intro x hxC hxD
  exact hCD (periodic_orbits_eq_of_inter_nonempty hC hD ⟨x, hxC, hxD⟩)

/-- Finitely many limit cycles inside the square have disjoint open isolating neighborhoods,
each still contained in the square. -/
theorem exists_disjoint_isolating_neighborhoods {V : PolynomialVectorField}
    (S : Finset (Set Plane))
    (hcycles : ∀ C ∈ S, IsLimitCycle V C ∧ C ⊆ square) :
    ∃ U : Set Plane → Set Plane, (S : Set (Set Plane)).PairwiseDisjoint U ∧
      ∀ C ∈ S, IsOpen (U C) ∧ C ⊆ U C ∧ U C ⊆ square ∧
        ∀ D, IsPeriodicOrbit V D → D ⊆ U C → D = C := by
  classical
  have hfilters : (S : Set (Set Plane)).PairwiseDisjoint (fun C => 𝓝ˢ C) := by
    intro C hC D hD hCD
    exact (SeparatedNhds.of_isCompact_isCompact
      (Hilbert16.Flows.IsPeriodicOrbit.isCompact (hcycles C hC).1.1)
      (Hilbert16.Flows.IsPeriodicOrbit.isCompact (hcycles D hD).1.1)
      (periodic_orbits_disjoint (hcycles C hC).1.1 (hcycles D hD).1.1 hCD)).disjoint_nhdsSet
  obtain ⟨N, hN, hNdisjoint⟩ :=
    hfilters.exists_mem_filter_basis S.finite_toSet (fun C => hasBasis_nhdsSet C)
  have hisolating (C : S) : ∃ W : Set Plane, IsOpen W ∧ C.val ⊆ W ∧
      ∀ D, IsPeriodicOrbit V D → D ⊆ W → D = C.val := (hcycles C C.property).1.2
  choose W hWopen hCW hWisolating using hisolating
  let U : Set Plane → Set Plane := fun C =>
    if hC : C ∈ S then (N C ∩ W ⟨C, hC⟩) ∩ square else ∅
  have hUN (C : Set Plane) : U C ⊆ N C := by
    by_cases hC : C ∈ S
    · simp only [U, dite_eq_left hC]
      exact fun _ hx => hx.1.1
    · simp [U, hC]
  have hUdisjoint : (S : Set (Set Plane)).PairwiseDisjoint U := by
    intro C hC D hD hCD
    exact (hNdisjoint hC hD hCD).mono (hUN C) (hUN D)
  have hsquare : IsOpen square := by
    change IsOpen ({z : Plane | |z.1| < 1} ∩ {z : Plane | |z.2| < 1})
    exact (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  refine ⟨U, hUdisjoint, ?_⟩
  intro C hC
  have hUeq : U C = (N C ∩ W ⟨C, hC⟩) ∩ square := dite_eq_left hC
  rw [hUeq]
  refine ⟨((hN C).1.inter (hWopen ⟨C, hC⟩)).inter hsquare, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨(hN C).2 hx, hCW ⟨C, hC⟩ hx⟩, (hcycles C hC).2 hx⟩
  · exact fun _ hx => hx.2
  · intro D hD hDU
    exact hWisolating ⟨C, hC⟩ D hD (fun _ hx => (hDU hx).1.2)

end Hilbert16.Rotation
