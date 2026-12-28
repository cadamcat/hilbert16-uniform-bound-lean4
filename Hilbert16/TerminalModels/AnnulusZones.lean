import Hilbert16.Blueprint.Subdivision.Covers.Regular2
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DefinablePolynomialFamilies
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoxRecursion
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.TerminalModels.AnnulusBands
import Hilbert16.TerminalModels.AnnulusCells
import Hilbert16.TerminalModels.AnnulusDefs
import Hilbert16.TerminalModels.AnnulusFramed
import Hilbert16.TerminalModels.AnnulusGrid
import Hilbert16.TerminalModels.AnnulusRootZone
import Hilbert16.TerminalModels.AnnulusZoneCells
import Hilbert16.TerminalModels.AnnulusZoneRootBox
import Hilbert16.TerminalModels.LaterFrameBasic
/-! # The state-rate resonance zone of a monomial annulus

For state power `m ≠ 1` and clock power `λ ≠ 0`, the weighted state
`z τ^(λ/(m-1))` has a simple zero of its Euler rate where the state rate is
the resonant rate `-λ/(m-1)`. Before any later tolerance, the annulus is
split into a neighborhood of this resonance where the generators not
parallel to the weight are small (a regular simple-root box in the weighted
chart), bounded cells of that neighborhood, and the non-resonant rest.
Source: 09-subdivision.tex:233–254,556–650.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The zone cover: finitely many open definable parts of the annulus, each
away from the resonance, inside the resonance zone with the non-parallel
generators small, or a bounded cell.
Source: 09-subdivision.tex:233–254,556–650. -/
theorem annulus_zone_cover {P : ScalarIdentityPiece A} {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) (N : AnnulusForm P ε) (hN : N.Regular) (hm : N.statePower ≠ 1)
    (hl : N.clockPower ≠ 0) {κ δ₀ : ℝ} (hκ : 0 < κ) (hδ₀ : 0 < δ₀) :
    ∃ κ' : ℝ, 0 < κ' ∧ κ' ≤ κ ∧
    ∃ (n : ℕ) (U : Fin n → Set (Space (a + 2))) (hsub : ∀ i, U i ⊆ P.region)
      (_ : ∀ i p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U i})
      (_ : ∀ i, GloballySubanalytic (U i)), P.region ⊆ (⋃ i, U i) ∧ ∀ i,
      (∀ x ∈ U i, κ' / 2 ≤ |annulusStateRate N x - annulusResonantRate N|) ∨
      (∀ x ∈ U i, |annulusStateRate N x - annulusResonantRate N| < κ ∧
        ∀ k, N.profiles.clockPower k - annulusResonantWeight N * N.profiles.statePower k ≠ 0 →
          |annulusGen N x k| < δ₀) ∨
      (∃ (Λ : ℝ) (τ₀ z₀ : Space a → ℝ), GloballySubanalyticOn univ τ₀ ∧
        GloballySubanalyticOn univ z₀ ∧ ∀ x ∈ U i, CellBounds P Λ τ₀ z₀ x) := by
  classical
  set r := N.profiles.count
  set Rres := annulusResonantRate N with hRres
  have hm1 : (N.statePower : ℝ) - 1 ≠ 0 := by
    intro h; apply hm; exact_mod_cast (sub_eq_zero.mp h)
  have hlR : (N.clockPower : ℝ) ≠ 0 := by exact_mod_cast hl
  have hRres0 : 0 < |Rres| := abs_pos.mpr (by
    simp only [hRres, annulusResonantRate]; exact div_ne_zero (neg_ne_zero.mpr hlR) hm1)
  set κ' := min κ (|Rres| / 2) with hκ'def
  have hκ'0 : 0 < κ' := lt_min hκ (by positivity)
  set δ₁ := min δ₀ ε with hδ₁def
  have hδ₁0 : 0 < δ₁ := lt_min hδ₀ hε
  set f : Space (a + 2) → ℝ := fun x => |annulusStateRate N x - Rres| with hfdef
  have hfdef' : GloballySubanalyticOn P.region f :=
    globallySubanalyticOn_abs (globallySubanalyticOn_signed_sub (annulusStateRate_definable N)
      (GloballySubanalyticOn.const P.region_definable Rres) 1 |>.congr (fun x _ => by simp))
  have hfcont : ∀ p, ContinuousOn (fun z : Plane => f (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region} := fun p =>
    ((annulusStateRate_continuousOn N p).sub continuousOn_const).abs
  have hcst : ∀ c : ℝ, GloballySubanalyticOn univ (fun _ : Space a => c) := fun c =>
    GloballySubanalyticOn.const (globallySubanalytic_univ a) c
  let np : Fin r → Prop := fun k =>
    N.profiles.clockPower k - annulusResonantWeight N * N.profiles.statePower k ≠ 0
  let Far := cutAbove P.region f (fun _ => κ' / 2)
  let Near := cutRegion P.region f (fun _ => -1) (fun _ => κ')
  let T : Fin r → Set (Space (a + 2)) := fun k => if np k then genBelow N k δ₀ else P.region
  let Zone := Near ∩ {x | ∀ k, x ∈ T k}
  let Cell : Fin r → Set (Space (a + 2)) := fun k => if np k then Near ∩ genAbove N k (δ₁ / 2) else Far
  let Uf : Unit ⊕ Unit ⊕ Fin r → Set (Space (a + 2)) :=
    Sum.elim (fun _ => Far) (Sum.elim (fun _ => Zone) Cell)
  let e := Fintype.equivFin (Unit ⊕ Unit ⊕ Fin r)
  have hFar : Far ⊆ P.region ∧ GloballySubanalytic Far ∧
      ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ Far} :=
    ⟨cutAbove_subset _ _ _, cutAbove_definable P.region_definable hfdef' (hcst _),
      cutAbove_fiber_open P.region_fiber_open hfcont _⟩
  have hNear : Near ⊆ P.region ∧ GloballySubanalytic Near ∧
      ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ Near} :=
    ⟨cutRegion_subset _ _ _ _, cutRegion_definable P.region_definable hfdef' (hcst _) (hcst _),
      cutRegion_fiber_open P.region_fiber_open hfcont _ _⟩
  have hT : ∀ k, T k ⊆ P.region ∧ GloballySubanalytic (T k) ∧
      ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ T k} := by
    intro k
    by_cases h : np k
    · simp only [T, h, ↓reduceIte]
      exact ⟨fun x hx => hx.1, genBelow_definable N hN k δ₀, genBelow_fiber_open N k δ₀⟩
    · simp only [T, h, ↓reduceIte]
      exact ⟨subset_rfl, P.region_definable, P.region_fiber_open⟩
  have hU : ∀ i, Uf i ⊆ P.region ∧ GloballySubanalytic (Uf i) ∧
      ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ Uf i} := by
    rintro (_ | _ | k)
    · exact hFar
    · simp only [Uf, Sum.elim_inr, Sum.elim_inl]
      refine ⟨fun x hx => hx.1.1, hNear.2.1.inter
        (globallySubanalytic_forall_fin _ fun k => (hT k).2.1), fun p => ?_⟩
      have h := (hNear.2.2 p).inter (isOpen_iInter_of_finite fun k => (hT k).2.2 p)
      convert h using 1
      ext z
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact Iff.rfl
    · by_cases h : np k
      · simp only [Uf, Sum.elim_inr, Cell, h, ↓reduceIte]
        exact ⟨fun x hx => hx.1.1, hNear.2.1.inter (genAbove_definable N hN k _),
          fun p => (hNear.2.2 p).inter (genAbove_fiber_open N k _ p)⟩
      · simp only [Uf, Sum.elim_inr, Cell, h, ↓reduceIte]
        exact hFar
  refine ⟨κ', hκ'0, min_le_left _ _, Fintype.card (Unit ⊕ Unit ⊕ Fin r), fun i => Uf (e.symm i),
    fun i => (hU _).1, fun i => (hU _).2.2, fun i => (hU _).2.1, ?_, fun i => ?_⟩
  · intro x hx
    by_cases hfar : κ' / 2 < f x
    · exact mem_iUnion.mpr ⟨e (Sum.inl ()), by rw [Equiv.symm_apply_apply]; exact ⟨hx, hfar⟩⟩
    have hnear : x ∈ Near := ⟨hx, by have := abs_nonneg (annulusStateRate N x - Rres)
                                     show (-1 : ℝ) < f x; linarith, by
      have := not_lt.mp hfar; show f x < κ'; linarith⟩
    by_cases hall : ∀ k, np k → |annulusGen N x k| < δ₁
    · refine mem_iUnion.mpr ⟨e (Sum.inr (Sum.inl ())), ?_⟩
      rw [Equiv.symm_apply_apply]
      refine ⟨hnear, fun k => ?_⟩
      by_cases h : np k
      · simp only [T, h, ↓reduceIte]
        exact ⟨hx, (hall k h).trans_le (min_le_left _ _)⟩
      · simp only [T, h, ↓reduceIte]; exact hx
    · push Not at hall
      obtain ⟨k, hk, hkx⟩ := hall
      refine mem_iUnion.mpr ⟨e (Sum.inr (Sum.inr k)), ?_⟩
      rw [Equiv.symm_apply_apply]
      simp only [Uf, Sum.elim_inr, Cell, hk, ↓reduceIte]
      exact ⟨hnear, hx, by linarith⟩
  · dsimp only
    generalize e.symm i = ι0
    rcases ι0 with _ | _ | k
    · exact Or.inl fun x hx => hx.2.le
    · refine Or.inr (Or.inl fun x hx => ⟨lt_of_lt_of_le hx.1.2.2 (min_le_left _ _), fun k hk => ?_⟩)
      have := hx.2 k
      simp only [T] at this
      rw [if_pos hk] at this
      exact this.2
    · by_cases h : np k
      · refine Or.inr (Or.inr ⟨zoneRatio N δ₁ k, zoneTau N δ₁ k, zoneZ N δ₁ k,
          zoneTau_definable hε.le N hN hδ₁0.le k, zoneZ_definable hε.le N hN hδ₁0.le k,
          fun x hx => ?_⟩)
        simp only [Uf, Sum.elim_inr, Cell, h, ↓reduceIte] at hx
        exact zone_cell_window hε4 N hm hl hx.1.1 hδ₁0 (min_le_right _ _) (min_le_right _ _)
          hx.1.2.2 k h hx.2.2
      · left
        intro x hx
        simp only [Uf, Sum.elim_inr, Cell, h, ↓reduceIte] at hx
        exact hx.2.le

/-- Near the state-rate resonance the annulus is a regular simple-root box in
the weighted chart or a bounded cell, so that part has a later frame; the rest
is a non-resonant annulus. Source: 09-subdivision.tex:233–254,556–650. -/
theorem annulus_zone_split {P : ScalarIdentityPiece A} {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) (N : AnnulusForm P ε) (hN : N.Regular) (hatlas : P.HasLiteralChartAtlas) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ D : ScalarPieceSubdivision P, ∀ k,
      HasLaterFrame (D.piece k) ε ∨
        ∃ (hsub : (D.piece k).region ⊆ P.region)
          (hcoord : (D.piece k).coordinate = P.coordinate)
          (hscalar : (D.piece k).scalar = P.scalar),
          ∀ x ∈ (D.piece k).region, (N.statePower ≠ 1 → N.clockPower ≠ 0 →
            κ ≤ |annulusStateRate N x - annulusResonantRate N|) := by
  by_cases hres : N.statePower ≠ 1 ∧ N.clockPower ≠ 0
  · obtain ⟨hm, hl⟩ := hres
    obtain ⟨κ, δ₀, hκ, hδ₀, hroot⟩ := annulus_zone_root_box hε hε4 N hN hatlas hm hl
    obtain ⟨FC, hFC⟩ := annulus_cell_framed hε hε4 N hN hatlas
    obtain ⟨κ', hκ', -, n, U, hsub, hopen, hdef, hcover, hU⟩ :=
      annulus_zone_cover hε hε4 N hN hm hl hκ hδ₀
    refine ⟨κ' / 2, by positivity,
      { count := n
        piece := fun i => restrictScalarPiece P (U i) (hsub i) (hopen i) (hdef i)
        subset := hsub
        dense := fun p z hz => ?_ }, fun i => ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hz)
      exact mem_iUnion.mpr ⟨i, subset_closure hi⟩
    · rcases hU i with hfar | hzone | ⟨Λ, τ₀, z₀, hτ₀, hz₀, hcell⟩
      · exact Or.inr ⟨hsub i, rfl, rfl, fun x hx _ _ => hfar x hx⟩
      · exact Or.inl (hroot _ (hsub i) rfl rfl hzone)
      · exact Or.inl ⟨FC, fun η hη hηε =>
          hFC η hη hηε Λ τ₀ z₀ hτ₀ hz₀ _ (hsub i) rfl rfl hcell⟩
  · refine ⟨1, one_pos, identityPieceSubdivision P, fun k => Or.inr ⟨subset_rfl, rfl, rfl,
      fun x hx hm hl => (hres ⟨hm, hl⟩).elim⟩⟩

end Hilbert16.TerminalModels
