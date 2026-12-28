import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.BandEstimates
import Hilbert16.CleanRoom.Calculus.ColumnContours
import Hilbert16.CleanRoom.Calculus.NestedContours
import Hilbert16.CleanRoom.Calculus.ServedBackgrounds
import Hilbert16.CleanRoom.Calculus.SetupNesting
import Hilbert16.PackageProofs.RetainedContours.Construction.Geometry
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
import Hilbert16.PackageProofs.RetainedContours.Construction.Nesting
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # Nested geometries of a regular determination

Over regular columns the regular determination has, for two larger side powers and twice and four times the join
angles of the contour settings, two geometries with the same side weight whose rooms are nested at every far column:
the side of the narrower one with twice its side width lies below the side of the wider one, and its good contour lies
a collar above that of the wider one.
Source: `02-flags.tex:581–634,659–697,729–774`; `03-separation.tex:114–147`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- One determination for all bands is compatible with itself. Source: `02-flags.tex:581–634`. -/
theorem bandCompatible_single {D : BandDetermination P} {N : ℕ} {width start : ℝ}
    (H : PathEstimates P (fun _ _ => D) N width start) : BandCompatible H start := by
  intro σ j h u hu t t0 _
  have order := H.rate_order j ⟨j.val + 1, h⟩ u (Fin.lt_def.mpr (by simp)) hu
  have gap : 0 ≤ t * (P.rate j u - P.rate ⟨j.val + 1, h⟩ u) / 4 := by
    apply div_nonneg (mul_nonneg t0 (by linarith)) (by norm_num)
  linarith

namespace RegularColumns

variable {c : ContourSettings m} {D₀ : BandDetermination P} {N : ℕ} {start e M width : ℝ}

/-- The regular determination over regular columns has two nested geometries, with larger side powers and twice and
four times the join angles of the settings. Source: `02-flags.tex:581–634,659–697,729–774`;
`03-separation.tex:114–147`. -/
theorem exists_nestedGeometries (X : RegularColumns c P D₀ N start e M width) (e0 : 0 ≤ e)
    (pathStart : P.start ≤ start)
    (dominance : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ c.weight)
    {p₂ p₁ : ℝ} (lower₂ : c.power < p₂) (lower₁ : p₂ < p₁) (top : p₁ ≤ 4)
    (room : ∀ j, 16 * c.join j * c.least ≤ 1) {s : ℝ} (late : start < s)
    (large : ∀ u, s < u → ∀ l, sideFloor m c.weight p₂ p₁ ≤ P.referenceLog l u) :
    ∃ G G₂ : AngularGeometry P, G.commonStart = s ∧ G₂.commonStart = s ∧
      G.determination = (fun _ _ => D₀) ∧ G₂.determination = (fun _ _ => D₀) ∧
      G.sideWeight = c.weight ∧ G.sidePower = p₁ ∧ G.epsilon = (fun j => 4 * c.join j) ∧
      G.error = X.contourError ∧
      G₂.sideWeight = c.weight ∧ G₂.sidePower = p₂ ∧ G₂.epsilon = (fun j => 2 * c.join j) ∧
      G₂.error = X.contourError ∧
      G.jetOrder = N ∧ G.bufferPower = 8 ∧ G.constant = c.constant + 4 + 100 ∧ G.polylogPower = c.polylog ∧
      G₂.jetOrder = N ∧ G₂.bufferPower = 8 ∧ G₂.constant = c.constant + 4 + 100 ∧ G₂.polylogPower = c.polylog ∧
      (∀ u, s < u → ∀ sign j, (G₂.room sign j).side u + 2 * (G₂.room sign j).sideWidth u ≤ (G.room sign j).side u ∧
        (G.room sign j).good u + (G₂.room sign j).collarWidth u ≤ (G₂.room sign j).good u) ∧
      (∀ u, s < u → ∀ sign (j : Fin m), j.val = 0 → (G.room sign j).lower u = -((G.room sign j).good u / 4)) ∧
      ∀ u, s < u → ∀ sign j, 1 / P.rate j u ≤ (G.room sign j).good u ∧ 1 / P.rate j u ≤ (G₂.room sign j).good u := by
  obtain ⟨H, const, poly, err, exc⟩ := X.serve D₀ (fun u hu => (X.trial u hu).mono (by linarith)) X.defect
  have regime (u : ℝ) (hu : start < u) := X.regime H err u hu
  have joins₂ : ∀ j, c.least ≤ 2 * c.join j ∧ 4 * (2 * c.join j) * c.least ≤ 1 := fun j => by
    have h := c.joins j
    have l0 := c.least_positive
    constructor <;> nlinarith [room j]
  have joins₁ : ∀ j, c.least ≤ 4 * c.join j ∧ 4 * (4 * c.join j) * c.least ≤ 1 := fun j => by
    have h := c.joins j
    have l0 := c.least_positive
    constructor <;> nlinarith [room j]
  have two : 2 ≤ p₂ := c.power_lower.trans lower₂.le
  let c₂ := c.widen (fun j => 2 * c.join j) p₂ two (lower₁.le.trans top) joins₂
  let c₁ := c.widen (fun j => 4 * c.join j) p₁ (two.trans lower₁.le) top joins₁
  let T₂ : Setup H := c₂.setup H const.le poly.le regime
  let T₁ : Setup H := c₁.setup H const.le poly.le regime
  have compatible : BandCompatible H start := bandCompatible_single H
  have reach : T₂.S0 < s := late
  have control₂ : ErrorControl T₂ X.contourError := X.control (c' := c₂) H err exc const.le poly.le regime rfl rfl
  have control₁ : ErrorControl T₁ X.contourError := X.control (c' := c₁) H err exc const.le poly.le regime rfl rfl
  let G₂ : AngularGeometry P := T₂.geometry compatible reach (pathStart.trans late.le) dominance X.contourError control₂
  let G : AngularGeometry P := T₁.geometry compatible reach (pathStart.trans late.le) dominance X.contourError control₁
  refine ⟨G, G₂, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, fun u hu sign j => ?_, fun u hu sign j hj => ?_, fun u hu sign j => ?_⟩
  rotate_left
  · obtain ⟨lowerEq, goodEq, -, -⟩ := T₁.room_eq compatible reach (σ := sign) (j := j) hu.le
    have lowerG : (G.room sign j).lower u = T₁.lowerF sign j u := lowerEq
    have goodG : (G.room sign j).good u = T₁.good sign j u := goodEq
    rw [lowerG, goodG]
    simp only [Setup.lowerF, dif_pos hj]
  · obtain ⟨-, goodEq, -, -⟩ := T₁.room_eq compatible reach (σ := sign) (j := j) hu.le
    obtain ⟨-, goodEq₂, -, -⟩ := T₂.room_eq compatible reach (σ := sign) (j := j) hu.le
    have goodG : (G.room sign j).good u = T₁.good sign j u := goodEq
    have goodG₂ : (G₂.room sign j).good u = T₂.good sign j u := goodEq₂
    rw [goodG, goodG₂]
    exact ⟨(T₁.good_bounds sign j (late.trans hu)).1, (T₂.good_bounds sign j (late.trans hu)).1⟩
  have started : start < u := late.trans hu
  have nested := setup_nested T₂ compatible pathStart dominance X.contourError control₂ G started hu (X.small u started)
    (X.small u started) rfl (le_refl p₁) lower₁ (large u hu)
    (fun p => by change 2 * (2 * c.join p) ≤ 4 * c.join p; linarith)
    (fun s l i _ => by
      show ‖D₀.logarithm i (atHeight s u ((G.room s l).side u)) - D₀.logarithm i (atHeight s u ((G.room s l).side u))‖ ≤ _
      rw [sub_self, norm_zero]
      exact div_nonneg (sideTolerance_pos (w := c.weight) (by linarith [c.weight_large]) m).le (by positivity))
    (fun s p => by
      show ‖D₀.logarithm p (atHeight s u ((G.room s p).good u)) - D₀.logarithm p (atHeight s u ((G.room s p).good u))‖ ≤ _
      rw [sub_self, norm_zero]
      have rate := ((regime u started).rate_pos' p)
      have positive : 0 < 4 * c.join p := by linarith [(joins₁ p).1, c.least_positive]
      change 0 ≤ 4 * c.join p / (8 * P.rate p u)
      positivity)
  obtain ⟨-, good₂, side₂, -⟩ := T₂.room_eq compatible reach (σ := sign) (j := j) hu.le
  have side : (G₂.room sign j).side u = T₂.side sign j u := side₂
  have good : (G₂.room sign j).good u = T₂.good sign j u := good₂
  have width : (G₂.room sign j).sideWidth u = T₂.sw j u := rfl
  have collar : (G₂.room sign j).collarWidth u = T₂.cw j u := rfl
  rw [side, width, good, collar]
  exact ⟨nested.2 sign j, by linarith [nested.1 sign j]⟩

end RegularColumns

#print axioms bandCompatible_single
#print axioms RegularColumns.exists_nestedGeometries

end Hilbert16.CleanRoom
