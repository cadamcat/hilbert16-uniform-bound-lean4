import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Linarith
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.DerivativeDefinability
import Hilbert16.Preparation.Statements
/-!
# Prepared covers for identically vanishing families

When every member of a family vanishes identically on a source cylinder
whose scalar section avoids zero, the cylinder sign-splits into two
definable pieces, each prepared with all-zero coefficients, zero center
and matching side. No compactness is needed.
-/

namespace Hilbert16.Preparation

open Set Filter Topology

/-- An identically vanishing family has a two-piece prepared cover of its
source cylinder. -/
theorem exists_vanishing_family_cylinder_prepared_cover
    {n N : ℕ} (F : Fin N → Space n × ℝ → ℝ)
    (D : Set (Space n)) (K : Set ℝ)
    (hD : GloballySubanalytic D)
    (hKdef : GloballySubanalytic {z : Space 1 | z 0 ∈ K})
    (hscalar : ∀ t ∈ K, t ≠ 0)
    (hzero : ∀ i (z : Space (n + 1)),
      z ∈ {z : Space (n + 1) | Fin.init z ∈ D ∧ z (Fin.last n) ∈ K} →
      F i (Fin.init z, z (Fin.last n)) = 0) :
    ∃ (J : ℕ) (piece : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (piece k)) ∧
      (∀ k, piece k ⊆ {z : Space (n + 1) |
        Fin.init z ∈ D ∧ z (Fin.last n) ∈ K}) ∧
      (∀ k l, k ≠ l → Disjoint (piece k) (piece l)) ∧
      (∀ z, z ∈ {z : Space (n + 1) |
        Fin.init z ∈ D ∧ z (Fin.last n) ∈ K} ↔ ∃ k, z ∈ piece k) ∧
      ∀ k, Nonempty (PreparedFamily (piece k)
        (fun i z => F i (Fin.init z, z (Fin.last n)))) := by
  classical
  set S : Set (Space (n + 1)) :=
    {z : Space (n + 1) | Fin.init z ∈ D ∧ z (Fin.last n) ∈ K} with hSdef
  have hS : GloballySubanalytic S :=
    (hD.coordinatePreimage Fin.castSucc).inter
      (hKdef.coordinatePreimage (fun _ => Fin.last n))
  have hFzero : ∀ i z, z ∈ S →
      F i (Fin.init z, z (Fin.last n)) = 0 :=
    fun i z hz => hzero i z hz
  have hlast : GloballySubanalyticOn S
      (fun z : Space (n + 1) => z (Fin.last n)) :=
    GloballySubanalyticOn.coordinate hS (Fin.last n)
  have hpos : GloballySubanalytic
      {z : Space (n + 1) | z ∈ S ∧ 0 < z (Fin.last n)} :=
    hlast.positive
  have hneg : GloballySubanalytic
      {z : Space (n + 1) | z ∈ S ∧ z (Fin.last n) < 0} := by
    have h := ((GloballySubanalyticOn.const hS 0).sub hlast hS).positive
    convert h using 1
    ext z
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hz, hlt⟩
      exact ⟨hz, by linarith⟩
    · rintro ⟨hz, hlt⟩
      exact ⟨hz, by linarith⟩
  -- All-zero prepared families on definable subcylinders.
  have hfam : ∀ (C : Set (Space (n + 1))) (hC : GloballySubanalytic C)
      (hCS : C ⊆ S) (side : ℝ) (hside : side = 1 ∨ side = -1)
      (hsign : ∀ z ∈ C, 0 < side * (z (Fin.last n) - 0)),
      Nonempty (PreparedFamily C
        (fun i z => F i (Fin.init z, z (Fin.last n)))) := by
    intro C hC hCS side hside hsign
    have hbase : GloballySubanalytic (parameterBase C) :=
      GloballySubanalytic.projection hC
    let Q : PreparedFamily C
        (fun i z => F i (Fin.init z, z (Fin.last n))) :=
      {
        center := fun _ => 0,
        centerDefinable := GloballySubanalyticOn.const hbase 0,
        centerAnalytic := analyticOn_const,
        side := side,
        sideSign := hside,
        centerSign := by simpa only [sub_zero] using hsign,
        centerClose := Or.inl (fun _ _ => rfl),
        coefficient := fun _ _ => 0,
        coefficientDefinable := fun _ => GloballySubanalyticOn.const hbase 0,
        coefficientAnalytic := fun _ => analyticOn_const,
        coefficientZero := fun _ => Or.inl (fun _ _ => rfl),
        exponent := fun _ => 0,
        argumentCount := 0,
        argumentCoefficient := fun j => Fin.elim0 j,
        argumentDefinable := fun j => Fin.elim0 j,
        argumentAnalytic := fun j => Fin.elim0 j,
        argumentExponent := fun j => Fin.elim0 j,
        unit := fun _ _ => 1,
        unitNeighborhood := ⟨univ, isOpen_univ, subset_univ _,
          fun _ => ⟨analyticOnNhd_const, fun _ _ => one_pos⟩⟩,
        boundedArguments := by
          intro z _ j
          exact Fin.elim0 j,
        representation := by
          intro i z hz
          simp only [hFzero i z (hCS hz), zero_mul]
      }
    exact ⟨Q⟩
  set Spos : Set (Space (n + 1)) :=
    {z : Space (n + 1) | z ∈ S ∧ 0 < z (Fin.last n)} with hSposdef
  set Sneg : Set (Space (n + 1)) :=
    {z : Space (n + 1) | z ∈ S ∧ z (Fin.last n) < 0} with hSnegdef
  have h0 : (fun k : Fin 2 =>
      if k = 0 then Spos else Sneg) 0 = Spos := by simp
  have h1 : (fun k : Fin 2 =>
      if k = 0 then Spos else Sneg) 1 = Sneg := by simp
  have hdisj01 : Disjoint Spos Sneg := by
    rw [Set.disjoint_left]
    rintro z ⟨_, hpos⟩ ⟨_, hneg⟩
    exact absurd (hpos.trans hneg) (lt_irrefl _)
  refine ⟨2, fun k => if k = 0 then Spos else Sneg, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · simp only [Fin.mk_zero, Fin.mk_one, h0, h1]
      exact hpos
    · simp only [Fin.mk_zero, Fin.mk_one, h0, h1]
      exact hneg
  · intro k z hz
    fin_cases k
    · simp only [Fin.mk_zero, Fin.mk_one, h0, h1] at hz
      exact hz.1
    · simp only [Fin.mk_zero, Fin.mk_one, h0, h1] at hz
      exact hz.1
  · intro k l hkl
    fin_cases k <;> fin_cases l <;>
      simp only [Fin.mk_zero, Fin.mk_one, h0, h1] at hkl ⊢
    · exact absurd rfl hkl
    · exact hdisj01
    · exact hdisj01.symm
    · exact absurd rfl hkl
  · intro z
    constructor
    · intro hz
      rcases lt_or_gt_of_ne (hscalar _ hz.2) with h | h
      · exact ⟨1, by rw [h1]; exact ⟨hz, h⟩⟩
      · exact ⟨0, by rw [h0]; exact ⟨hz, h⟩⟩
    · rintro ⟨k, hk⟩
      fin_cases k
      · simp only [Fin.mk_zero, Fin.mk_one, h0, h1] at hk
        exact hk.1
      · simp only [Fin.mk_zero, Fin.mk_one, h0, h1] at hk
        exact hk.1
  · intro k
    fin_cases k
    · simp only [Fin.mk_zero, Fin.mk_one, h0, h1]
      apply hfam _ hpos (fun z hz => hz.1) 1 (Or.inl rfl)
      intro z hz
      simpa only [one_mul, sub_zero] using hz.2
    · simp only [Fin.mk_zero, Fin.mk_one, h0, h1]
      apply hfam _ hneg (fun z hz => hz.1) (-1) (Or.inr rfl)
      intro z hz
      have hlt : z (Fin.last n) < 0 := hz.2
      simpa only [neg_mul, one_mul, sub_zero, neg_pos] using hlt

end Hilbert16.Preparation
