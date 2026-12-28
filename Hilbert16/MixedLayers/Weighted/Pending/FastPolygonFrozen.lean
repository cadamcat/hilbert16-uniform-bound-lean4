import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastCentralPassage.Polygon
import Hilbert16.MixedLayers.FastCentralPassage.Room
import Hilbert16.MixedLayers.Pending.MixedCoefficientBoxOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastPolygonOKOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastPolygonSides
import Hilbert16.MixedLayers.Weighted.Pending.FastSideSolution
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem mixedFastPolygonOK_isOpen (S : MixedSpec) :
    IsOpen {r : (ℂ × ℂ) × (ℂ × ℂ) | MixedFastPolygonOK S r.1.1 r.1.2 r.2} := by
  classical
  let H : Set ((ℂ × ℂ) × (ℂ × ℂ)) := {r | r.1.1 ≠ 0}
  let large : Set ((ℂ × ℂ) × (ℂ × ℂ)) := {r | S.fastLower + 1 < ‖r.1.1‖}
  let d₁ : Set ((ℂ × ℂ) × (ℂ × ℂ)) := {r | 0 < (r.1.2 / r.1.1 * r.2.1).re}
  let d₂ : Set ((ℂ × ℂ) × (ℂ × ℂ)) := {r | 0 < (r.1.2 / r.1.1 * r.2.2).re}
  let dm : Set ((ℂ × ℂ) × (ℂ × ℂ)) :=
    {r | 0 < (r.1.2 - r.1.2 / r.1.1 * (r.2.1 + r.2.2)).re}
  let tilt₁ : Set ((ℂ × ℂ) × (ℂ × ℂ)) := {r | 2 * |r.2.1.im| < r.2.1.re}
  let tilt₂ : Set ((ℂ × ℂ) × (ℂ × ℂ)) := {r | 2 * |r.2.2.im| < r.2.2.re}
  let long₁ : Set ((ℂ × ℂ) × (ℂ × ℂ)) :=
    {r | 4 / S.fastLower * Real.log (‖r.1.1‖ + 2) < r.2.1.re}
  let long₂ : Set ((ℂ × ℂ) × (ℂ × ℂ)) :=
    {r | 4 / S.fastLower * Real.log (‖r.1.1‖ + 2) < r.2.2.re}
  let sumShort : Set ((ℂ × ℂ) × (ℂ × ℂ)) :=
    {r | 2 * (r.2.1.re + r.2.2.re) < r.1.1.re}
  have hLcont : Continuous (fun r : (ℂ × ℂ) × (ℂ × ℂ) => r.1.1) := by fun_prop
  have hH : IsOpen H := by
    dsimp [H]
    exact (isOpen_ne : IsOpen {z : ℂ | z ≠ 0}).preimage hLcont
  have hLcontOn : ContinuousOn (fun r : (ℂ × ℂ) × (ℂ × ℂ) => r.1.1) H :=
    hLcont.continuousOn
  have hWcontOn : ContinuousOn (fun r : (ℂ × ℂ) × (ℂ × ℂ) => r.1.2) H := by fun_prop
  have hratio : ContinuousOn (fun r : (ℂ × ℂ) × (ℂ × ℂ) => r.1.2 / r.1.1) H := by
    exact hWcontOn.div hLcontOn (by intro r hr; exact hr)
  have hD₁cont : ContinuousOn
      (fun r : (ℂ × ℂ) × (ℂ × ℂ) => (r.1.2 / r.1.1 * r.2.1).re) H := by
    have hp : ContinuousOn (fun r : (ℂ × ℂ) × (ℂ × ℂ) => r.1.2 / r.1.1 * r.2.1) H :=
      hratio.mul (by fun_prop)
    exact Complex.continuous_re.continuousOn.comp hp (fun _ _ => Set.mem_univ _)
  have hD₂cont : ContinuousOn
      (fun r : (ℂ × ℂ) × (ℂ × ℂ) => (r.1.2 / r.1.1 * r.2.2).re) H := by
    have hp : ContinuousOn (fun r : (ℂ × ℂ) × (ℂ × ℂ) => r.1.2 / r.1.1 * r.2.2) H :=
      hratio.mul (by fun_prop)
    exact Complex.continuous_re.continuousOn.comp hp (fun _ _ => Set.mem_univ _)
  have hDmcont : ContinuousOn
      (fun r : (ℂ × ℂ) × (ℂ × ℂ) =>
        (r.1.2 - r.1.2 / r.1.1 * (r.2.1 + r.2.2)).re) H := by
    have hsum : ContinuousOn (fun r : (ℂ × ℂ) × (ℂ × ℂ) => r.2.1 + r.2.2) H := by fun_prop
    have hp : ContinuousOn
        (fun r : (ℂ × ℂ) × (ℂ × ℂ) => r.1.2 / r.1.1 * (r.2.1 + r.2.2)) H :=
      hratio.mul hsum
    have hd : ContinuousOn
        (fun r : (ℂ × ℂ) × (ℂ × ℂ) => r.1.2 - r.1.2 / r.1.1 * (r.2.1 + r.2.2)) H :=
      hWcontOn.sub hp
    exact Complex.continuous_re.continuousOn.comp hd (fun _ _ => Set.mem_univ _)
  have hD₁open : IsOpen (H ∩ d₁) := by
    change IsOpen (H ∩ (fun r : (ℂ × ℂ) × (ℂ × ℂ) =>
      (r.1.2 / r.1.1 * r.2.1).re) ⁻¹' Set.Ioi 0)
    exact hD₁cont.isOpen_inter_preimage hH isOpen_Ioi
  have hD₂open : IsOpen (H ∩ d₂) := by
    change IsOpen (H ∩ (fun r : (ℂ × ℂ) × (ℂ × ℂ) =>
      (r.1.2 / r.1.1 * r.2.2).re) ⁻¹' Set.Ioi 0)
    exact hD₂cont.isOpen_inter_preimage hH isOpen_Ioi
  have hDmopen : IsOpen (H ∩ dm) := by
    change IsOpen (H ∩ (fun r : (ℂ × ℂ) × (ℂ × ℂ) =>
      (r.1.2 - r.1.2 / r.1.1 * (r.2.1 + r.2.2)).re) ⁻¹' Set.Ioi 0)
    exact hDmcont.isOpen_inter_preimage hH isOpen_Ioi
  have hlargeOpen : IsOpen large := by
    dsimp [large]
    exact isOpen_lt continuous_const (by fun_prop)
  have htilt₁open : IsOpen tilt₁ := by
    dsimp [tilt₁]
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have htilt₂open : IsOpen tilt₂ := by
    dsimp [tilt₂]
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have hargCont : Continuous (fun r : (ℂ × ℂ) × (ℂ × ℂ) => ‖r.1.1‖ + 2) := by fun_prop
  have hargMaps : Set.MapsTo (fun r : (ℂ × ℂ) × (ℂ × ℂ) => ‖r.1.1‖ + 2)
      Set.univ ({0}ᶜ : Set ℝ) := by
    intro r _
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    have hn := norm_nonneg r.1.1
    linarith
  have hlogOn : ContinuousOn
      (fun r : (ℂ × ℂ) × (ℂ × ℂ) => Real.log (‖r.1.1‖ + 2)) Set.univ := by
    simpa only [Function.comp_def] using
      (Real.continuousOn_log.comp hargCont.continuousOn hargMaps)
  have hlog : Continuous (fun r : (ℂ × ℂ) × (ℂ × ℂ) => Real.log (‖r.1.1‖ + 2)) :=
    continuousOn_univ.mp hlogOn
  have hlogScale : Continuous
      (fun r : (ℂ × ℂ) × (ℂ × ℂ) => 4 / S.fastLower * Real.log (‖r.1.1‖ + 2)) :=
    continuous_const.mul hlog
  have hlong₁open : IsOpen long₁ := by
    dsimp [long₁]
    exact isOpen_lt hlogScale (by fun_prop)
  have hlong₂open : IsOpen long₂ := by
    dsimp [long₂]
    exact isOpen_lt hlogScale (by fun_prop)
  have hsumOpen : IsOpen sumShort := by
    dsimp [sumShort]
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have hset :
      {r : (ℂ × ℂ) × (ℂ × ℂ) | MixedFastPolygonOK S r.1.1 r.1.2 r.2} =
        large ∩ ((H ∩ d₁) ∩ ((H ∩ d₂) ∩ ((H ∩ dm) ∩
          (tilt₁ ∩ (tilt₂ ∩ (long₁ ∩ (long₂ ∩ sumShort))))))) := by
    ext r
    simp only [Set.mem_setOf_eq, MixedFastPolygonOK, Set.mem_inter_iff, large, d₁, d₂, dm,
      tilt₁, tilt₂, long₁, long₂, sumShort, H, and_assoc]
    constructor
    · rintro ⟨hlarge, hd₁, hd₂, hdm, ht₁, ht₂, hl₁, hl₂, hs⟩
      have hne : r.1.1 ≠ 0 := by
        apply norm_pos_iff.mp
        have hf := S.fastLower_positive
        linarith
      exact ⟨hlarge, hne, hd₁, hne, hd₂, hne, hdm, ht₁, ht₂, hl₁, hl₂, hs⟩
    · rintro ⟨hlarge, _, hd₁, _, hd₂, _, hdm, ht₁, ht₂, hl₁, hl₂, hs⟩
      exact ⟨hlarge, hd₁, hd₂, hdm, ht₁, ht₂, hl₁, hl₂, hs⟩
  rw [hset]
  exact hlargeOpen.inter (hD₁open.inter (hD₂open.inter
    (hDmopen.inter (htilt₁open.inter (htilt₂open.inter
      (hlong₁open.inter (hlong₂open.inter hsumOpen)))))))

/- Proof sketch. Parameter space `P = ((ℂ × ℂ) × MixedCoefficientPoint S) × (ℂ × ℂ)` (finite-dimensional), `U` the stated set.
For openness, separate the nonzero-`L` open set, use continuity of `W/L` there for the damping inequalities, and express the
remaining strict inequalities and the coefficient box as finite intersections of open preimages. Apply
`mixedFast_side_solution` three times on `U`, with `L = q.1.1.1`, `W = q.1.1.2`, `x = q.1.2`, vertices `mixedFastPolygonVertex L q.2`
(analytic on `U`: `L ≠ 0` there by the first clause), side admissibility from `mixedFastPolygonOK_sides`, and initial values
`x.2.2.1` (`‖·‖ < ρ_s/4`: outer box, `S.damped_center h`), then the endpoint of side 1, then of side 2 (both analytic in `q`:
the `τ = 1` clause; norms `≤ ρ_s/4 + ρ_s/64`, `≤ ρ_s/4 + 2ρ_s/64`, all `≤ 3ρ_s/8`). `E q` is the endpoint of side 3; `z i` the side
solutions; the norm bound `< ρ_s/2` follows from `ρ_s/4 + 3ρ_s/64 < ρ_s/2`. -/
/-- The polygon solution with frozen offsets is holomorphic in the clocks, the coefficient point and the offsets on the
admissible configurations. Source: `08-mixed.tex:261–303`. -/
theorem mixedFast_polygon_frozen {S : MixedSpec} (h : S.damped = true) :
    ∃ E : ((ℂ × ℂ) × MixedCoefficientPoint S) × (ℂ × ℂ) → ℂ,
      AnalyticOnNhd ℂ E {q | MixedFastPolygonOK S q.1.1.1 q.1.1.2 q.2 ∧ q.1.2 ∈ mixedFastOuterBox S} ∧
      ∀ q : ((ℂ × ℂ) × MixedCoefficientPoint S) × (ℂ × ℂ),
        MixedFastPolygonOK S q.1.1.1 q.1.1.2 q.2 → q.1.2 ∈ mixedFastOuterBox S →
          ∃ z : Fin 3 → ℝ → ℂ, MixedFastPolygonSolution S q.1.1.1 q.1.1.2 q.1.2 q.2 z ∧ z 2 1 = E q := by
  classical
  let P := ((ℂ × ℂ) × MixedCoefficientPoint S) × (ℂ × ℂ)
  let U : Set P := {q | MixedFastPolygonOK S q.1.1.1 q.1.1.2 q.2 ∧ q.1.2 ∈ mixedFastOuterBox S}
  let L : P → ℂ := fun q => q.1.1.1
  let W : P → ℂ := fun q => q.1.1.2
  let x : P → MixedCoefficientPoint S := fun q => q.1.2
  let σ : P → ℂ × ℂ := fun q => q.2
  let v₀ : P → ℂ := fun q => mixedFastPolygonVertex (L q) (σ q) 0
  let v₁ : P → ℂ := fun q => mixedFastPolygonVertex (L q) (σ q) 1
  let v₂ : P → ℂ := fun q => mixedFastPolygonVertex (L q) (σ q) 2
  let v₃ : P → ℂ := fun q => mixedFastPolygonVertex (L q) (σ q) 3
  let y₀ : P → ℂ := fun q => (x q).2.2.1
  have hClockPair : AnalyticOnNhd ℂ (fun q : P => q.1.1) U := by
    have hfirst : AnalyticOnNhd ℂ (fun q : P => q.1) U := analyticOnNhd_fst
    have h := (analyticOnNhd_fst : AnalyticOnNhd ℂ
      (fun r : (ℂ × ℂ) × MixedCoefficientPoint S => r.1) Set.univ).comp hfirst
        (fun _ _ => Set.mem_univ _)
    simpa only [Function.comp_def] using h
  have hL : AnalyticOnNhd ℂ L U := by
    have h := (analyticOnNhd_fst : AnalyticOnNhd ℂ
      (fun r : ℂ × ℂ => r.1) Set.univ).comp hClockPair (fun _ _ => Set.mem_univ _)
    simpa [L, Function.comp_def] using h
  have hW : AnalyticOnNhd ℂ W U := by
    have h := (analyticOnNhd_snd : AnalyticOnNhd ℂ
      (fun r : ℂ × ℂ => r.2) Set.univ).comp hClockPair (fun _ _ => Set.mem_univ _)
    simpa [W, Function.comp_def] using h
  have hx : AnalyticOnNhd ℂ x U := by
    have hfirst : AnalyticOnNhd ℂ (fun q : P => q.1) U := analyticOnNhd_fst
    have h := (analyticOnNhd_snd : AnalyticOnNhd ℂ
      (fun r : (ℂ × ℂ) × MixedCoefficientPoint S => r.2) Set.univ).comp hfirst
        (fun _ _ => Set.mem_univ _)
    simpa [x, Function.comp_def] using h
  have hσ : AnalyticOnNhd ℂ σ U := by
    simpa [σ] using (analyticOnNhd_snd : AnalyticOnNhd ℂ
      (fun q : P => q.2) U)
  have hσ₁ : AnalyticOnNhd ℂ (fun q : P => (σ q).1) U := by
    have h := (analyticOnNhd_fst : AnalyticOnNhd ℂ
      (fun r : ℂ × ℂ => r.1) Set.univ).comp hσ (fun _ _ => Set.mem_univ _)
    simpa [Function.comp_def] using h
  have hσ₂ : AnalyticOnNhd ℂ (fun q : P => (σ q).2) U := by
    have h := (analyticOnNhd_snd : AnalyticOnNhd ℂ
      (fun r : ℂ × ℂ => r.2) Set.univ).comp hσ (fun _ _ => Set.mem_univ _)
    simpa [Function.comp_def] using h
  have hy₀ : AnalyticOnNhd ℂ y₀ U := by
    have hx₂ : AnalyticOnNhd ℂ (fun q : P => (x q).2) U := by
      have h := (analyticOnNhd_snd : AnalyticOnNhd ℂ
        (fun a : MixedCoefficientPoint S => a.2) Set.univ).comp hx
          (fun _ _ => Set.mem_univ _)
      simpa [Function.comp_def] using h
    have hx₂₂ : AnalyticOnNhd ℂ (fun q : P => ((x q).2).2) U := by
      have h := (analyticOnNhd_snd : AnalyticOnNhd ℂ
        (fun a : ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension) => a.2)
        Set.univ).comp hx₂ (fun _ _ => Set.mem_univ _)
      simpa [Function.comp_def] using h
    have hstate : AnalyticOnNhd ℂ (fun q : P => (((x q).2).2).1) U := by
      have h := (analyticOnNhd_fst : AnalyticOnNhd ℂ
        (fun a : ℂ × ComplexSpace S.ordinaryDimension => a.1) Set.univ).comp hx₂₂
          (fun _ _ => Set.mem_univ _)
      simpa [Function.comp_def] using h
    simpa [y₀] using hstate
  have hf : Continuous (fun q : P => (q.1.1, q.2)) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have hcoeff : Continuous (fun q : P => q.1.2) := continuous_snd.comp continuous_fst
  have hpolyOpen := (mixedFastPolygonOK_isOpen S).preimage hf
  have hboxOpen : IsOpen (mixedFastOuterBox S) := by
    simp only [mixedFastOuterBox, mixedCoefficientBox, Set.setOf_and]
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter
        ((isOpen_lt (by fun_prop) continuous_const).inter
          (isOpen_lt (by fun_prop) continuous_const)))
  have hcoeffOpen := hboxOpen.preimage hcoeff
  have hUeq : U =
      ((fun q : P => (q.1.1, q.2)) ⁻¹'
        {r : (ℂ × ℂ) × (ℂ × ℂ) | MixedFastPolygonOK S r.1.1 r.1.2 r.2}) ∩
        ((fun q : P => q.1.2) ⁻¹' mixedFastOuterBox S) := by
    ext q
    simp [U]
  have hU : IsOpen U := by
    rw [hUeq]
    exact hpolyOpen.inter hcoeffOpen
  have hL0 : ∀ q ∈ U, L q ≠ 0 := by
    intro q hq
    have hpoly : MixedFastPolygonOK S (L q) (W q) (σ q) := by
      exact hq.1
    have hlarge := hpoly.1
    apply norm_pos_iff.mp
    have hpos : 0 < ‖L q‖ := by
      have hfpos := S.fastLower_positive
      dsimp [L]
      linarith
    exact hpos
  have hxbox : ∀ q ∈ U, x q ∈ mixedFastOuterBox S := fun _ hq => hq.2
  have hy₀lt : ∀ q ∈ U, ‖y₀ q‖ < S.stateRadius / 4 := by
    intro q hq
    have hstate := (hxbox q hq).2.2.1
    rw [S.damped_center h, Complex.ofReal_zero, sub_zero] at hstate
    exact hstate
  have hy₀b : ∀ q ∈ U, ‖y₀ q‖ ≤ 3 * S.stateRadius / 8 := by
    intro q hq
    have hr := S.stateRadius_positive
    linarith [hy₀lt q hq]
  have hta₁ : AnalyticOnNhd ℂ v₁ U := by
    simpa [v₁, mixedFastPolygonVertex] using hσ₁.div hL (fun q hq => hL0 q hq)
  have hta₂ : AnalyticOnNhd ℂ v₂ U := by
    have hquot : AnalyticOnNhd ℂ (fun q : P => (σ q).2 / L q) U :=
      hσ₂.div hL (fun q hq => hL0 q hq)
    have hone : AnalyticOnNhd ℂ (fun _ : P => (1 : ℂ)) U := analyticOnNhd_const
    have hraw : AnalyticOnNhd ℂ (fun q : P => (1 : ℂ) - (σ q).2 / L q) U :=
      hone.sub hquot
    simpa [v₂, mixedFastPolygonVertex] using hraw
  have hside : ∀ q ∈ U, ∀ i : Fin 3,
      MixedFastSideOK S (L q) (W q)
        (mixedFastPolygonVertex (L q) (σ q) i.castSucc)
        (mixedFastPolygonVertex (L q) (σ q) i.succ) := by
    intro q hq i
    exact mixedFastPolygonOK_sides hq.1 i
  have hOne : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hside₀ : ∀ q ∈ U, MixedFastSideOK S (L q) (W q) (v₀ q) (v₁ q) := by
    intro q hq
    exact hside q hq 0
  have hside₁ : ∀ q ∈ U, MixedFastSideOK S (L q) (W q) (v₁ q) (v₂ q) := by
    intro q hq
    exact hside q hq 1
  have hside₂ : ∀ q ∈ U, MixedFastSideOK S (L q) (W q) (v₂ q) (v₃ q) := by
    intro q hq
    exact hside q hq 2
  obtain ⟨u₀, hu₀an, -, hu₀sol⟩ := mixedFast_side_solution h hU
    (L := L) (W := W) (ta := v₀) (tb := v₁) (y₀ := y₀) (x := x)
    hL hW analyticOnNhd_const hta₁ hy₀ hx hL0 hxbox hy₀b hside₀
  have hu₀end : ∀ q ∈ U, ‖u₀ q 1‖ ≤ ‖y₀ q‖ + S.stateRadius / 64 := by
    intro q hq
    exact ((hu₀sol q hq).2 1 hOne).1
  have hy₁b : ∀ q ∈ U, ‖u₀ q 1‖ ≤ 3 * S.stateRadius / 8 := by
    intro q hq
    have hr := S.stateRadius_positive
    calc
      ‖u₀ q 1‖ ≤ ‖y₀ q‖ + S.stateRadius / 64 := hu₀end q hq
      _ ≤ S.stateRadius / 4 + S.stateRadius / 64 := by linarith [hy₀lt q hq]
      _ ≤ 3 * S.stateRadius / 8 := by nlinarith
  have hy₁an : AnalyticOnNhd ℂ (fun q : P => u₀ q 1) U := hu₀an 1 hOne
  obtain ⟨u₁, hu₁an, -, hu₁sol⟩ := mixedFast_side_solution h hU
    (L := L) (W := W) (ta := v₁) (tb := v₂) (y₀ := fun q => u₀ q 1) (x := x)
    hL hW hta₁ hta₂ hy₁an hx hL0 hxbox hy₁b hside₁
  have hu₁end : ∀ q ∈ U, ‖u₁ q 1‖ ≤ ‖u₀ q 1‖ + S.stateRadius / 64 := by
    intro q hq
    exact ((hu₁sol q hq).2 1 hOne).1
  have hy₂b : ∀ q ∈ U, ‖u₁ q 1‖ ≤ 3 * S.stateRadius / 8 := by
    intro q hq
    have hr := S.stateRadius_positive
    calc
      ‖u₁ q 1‖ ≤ ‖u₀ q 1‖ + S.stateRadius / 64 := hu₁end q hq
      _ ≤ ‖y₀ q‖ + S.stateRadius / 64 + S.stateRadius / 64 := by linarith [hu₀end q hq]
      _ ≤ S.stateRadius / 4 + S.stateRadius / 64 + S.stateRadius / 64 := by
        linarith [hy₀lt q hq]
      _ ≤ 3 * S.stateRadius / 8 := by nlinarith
  have hy₂an : AnalyticOnNhd ℂ (fun q : P => u₁ q 1) U := hu₁an 1 hOne
  obtain ⟨u₂, hu₂an, -, hu₂sol⟩ := mixedFast_side_solution h hU
    (L := L) (W := W) (ta := v₂) (tb := v₃) (y₀ := fun q => u₁ q 1) (x := x)
    hL hW hta₂ analyticOnNhd_const hy₂an hx hL0 hxbox hy₂b hside₂
  let E : P → ℂ := fun q => u₂ q 1
  have hEa : AnalyticOnNhd ℂ E U := by
    simpa [E] using hu₂an 1 hOne
  refine ⟨E, ?_, ?_⟩
  · simpa [U] using hEa
  · intro q hq hqbox
    have hqU : q ∈ U := ⟨hq, hqbox⟩
    let z : Fin 3 → ℝ → ℂ := ![u₀ q, u₁ q, u₂ q]
    refine ⟨z, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [z, y₀, x] using (hu₀sol q hqU).1
      · simpa [z] using (hu₁sol q hqU).1
      · simpa [z] using (hu₂sol q hqU).1
      · intro i τ hτ
        fin_cases i
        · have hnorm := ((hu₀sol q hqU).2 τ hτ).1
          have hder := ((hu₀sol q hqU).2 τ hτ).2
          have hsmall : ‖u₀ q τ‖ < S.stateRadius / 2 := by
            have hr := S.stateRadius_positive
            have hy := hy₀lt q hqU
            linarith
          refine ⟨?_, ?_⟩
          · simpa [z] using hsmall
          · simpa [z, v₀, v₁] using hder
        · have hnorm := ((hu₁sol q hqU).2 τ hτ).1
          have hder := ((hu₁sol q hqU).2 τ hτ).2
          have hsmall : ‖u₁ q τ‖ < S.stateRadius / 2 := by
            have hr := S.stateRadius_positive
            have hy := hy₀lt q hqU
            have hprev := hu₀end q hqU
            linarith
          refine ⟨?_, ?_⟩
          · simpa [z] using hsmall
          · simpa [z, v₁, v₂] using hder
        · have hnorm := ((hu₂sol q hqU).2 τ hτ).1
          have hder := ((hu₂sol q hqU).2 τ hτ).2
          have hsmall : ‖u₂ q τ‖ < S.stateRadius / 2 := by
            have hr := S.stateRadius_positive
            have hy := hy₀lt q hqU
            have hprev₀ := hu₀end q hqU
            have hprev₁ := hu₁end q hqU
            linarith
          refine ⟨?_, ?_⟩
          · simpa [z] using hsmall
          · simpa [z, v₂, v₃] using hder
    · simpa [z, E]

end Hilbert16.MixedLayers
