import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.WeightedCurves.ChartColumns
import Hilbert16.CleanRoom.WeightedCurves.ColumnSlope
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.ColumnSweeps
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.SweepColumnDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.Separation.RealAnchors
/-! # The real sweeps of a weighted chart along the slow real curves of its core

A slow real curve of the core of a weighted chart over the free path of a member of a controlled family is a real
column controlled on the open interval where it is read: its ordinary point lies in the box room, the chart
backgrounds at it are the reference backgrounds of the path (the core reads the real backgrounds of the coordinates,
which the chart extension continues), its first two jets are the jets of the curve, and the geometric constants are
those of the family. So the pole sweeps along columns (`MixedWeightedChart.ColumnSweeps`) and their slope
(`MixedWeightedChart.column_slope`) give the far controls of the sweeps of the weighted labels of every working
request along every slow real curve: `MixedWeightedChart.curveSweeps`.
Source: `08-mixed.tex:579–644,1285–1297,1510–1528`; `02-flags.tex:842–917`; `04-calculus.tex:101–127`. -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers Hilbert16.CleanRoom
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart

variable (X : MixedWeightedChart word A) (array : PairedArray m n b) (R : PacketRequest m n k b)

/-- The listed labels and owned main uses of the working request. -/
def CurveBaseLabel : Type :=
  {l : Bool × PacketLabel m // l ∈ requestedMainLabels (X.plan array R).working}

instance : Fintype (X.CurveBaseLabel array R) := by
  unfold CurveBaseLabel; infer_instance

variable {X array R} in
/-- The prefix of a label on a band, read as a vector of the length of the band. -/
def curveLabelAlpha (p : X.CurveBaseLabel array R × Fin m) (h : p.1.val.2.1 = p.2.castSucc) : Space p.2.val :=
  cast (congrArg Space (by simpa using congrArg Fin.val h)) p.1.val.2.2

/-- The weighted labels of the working request up to the bin node, with nonnegative charge. -/
def CurveLabel : Type :=
  Σ p : X.CurveBaseLabel array R × Fin m,
    {h : p.1.val.2.1 = p.2.castSucc //
      X.LabelWeighted array p.1.val.1 p.2 (curveLabelAlpha p h) ∧
        p.2 ≤ X.binNode ∧ 0 ≤ X.charge (curveLabelAlpha p h)}

instance : Fintype (X.CurveLabel array R) :=
  Fintype.ofInjective (fun l : X.CurveLabel array R => l.1) (by
    intro x y hxy
    rcases x with ⟨px, xrest⟩
    rcases y with ⟨py, yrest⟩
    dsimp at hxy
    subst hxy
    rw [Subsingleton.elim xrest yrest])

/-- The pole lattices of the weighted labels of the working request: the sweeps of the chart for that request. -/
def CurveSweepIndex : Type :=
  Σ l : X.CurveLabel array R,
    Fin ((X.poleLattices (X.charge (curveLabelAlpha l.1 l.2.1)) l.2.2.2.2 l.1.2.val).count)

instance : Fintype (X.CurveSweepIndex array R) := by
  unfold CurveSweepIndex; infer_instance

instance : Finite (X.CurveSweepIndex array R) :=
  Finite.of_fintype _

end MixedWeightedChart

/-- The complex input of a real column is the complexification of the real input of its curve over its free path,
after the start of the path. -/
theorem SweepColumn.input_eq_complexify (T : SweepColumn F n) {u : ℝ} (hu : T.path.start < u) :
    T.input u = complexify (freePathInput T.path T.reference u) := by
  funext q
  refine Fin.addCases (fun j => ?_) (fun l => ?_) q
  · simp [SweepColumn.input, SweepColumn.value, freePathInput, complexify]
  · simp only [SweepColumn.input, freePathInput, complexify, Fin.append_right]
    have him : (T.path.freeLog (u : ℂ) l).im = 0 := T.path.freeLog_real u hu l
    have hz : T.path.freeLog (u : ℂ) l = ((T.path.freeLog (u : ℂ) l).re : ℂ) :=
      Complex.ext (by simp) (by simp [him])
    rw [hz, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- The first two jets of the complexified coordinates of a curve which is twice continuously differentiable on an
open set are the coordinates of its first two jets. -/
private theorem curve_coord_jets {x : ℝ → Space n} {u M : ℝ} {O : Set ℝ} (hO : IsOpen O) (hu : u ∈ O)
    (hsmooth : ∀ v ∈ O, ContDiffAt ℝ 2 x v) (h1 : ‖iteratedDeriv 1 x u‖ ≤ M)
    (h2 : ‖iteratedDeriv 2 x u‖ ≤ M) (i : Fin n) :
    ‖deriv (fun v : ℝ => complexify (x v) i) u‖ ≤ |M| ∧
      ‖deriv (deriv (fun v : ℝ => complexify (x v) i)) u‖ ≤ |M| := by
  have hd (v : ℝ) (hv : v ∈ O) : DifferentiableAt ℝ x v := (hsmooth v hv).differentiableAt (by norm_num)
  have hcoord (v : ℝ) (hv : v ∈ O) :
      HasDerivAt (fun w : ℝ => complexify (x w) i) ((deriv x v i : ℝ) : ℂ) v :=
    ((hasDerivAt_pi.mp (hd v hv).hasDerivAt) i).ofReal_comp
  have hfirst : deriv (fun w : ℝ => complexify (x w) i) =ᶠ[𝓝 u] fun v => ((deriv x v i : ℝ) : ℂ) := by
    filter_upwards [hO.mem_nhds hu] with v hv
    exact (hcoord v hv).deriv
  have hdd : DifferentiableAt ℝ (deriv x) u :=
    ((hsmooth u hu).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsecond : HasDerivAt (fun v => ((deriv x v i : ℝ) : ℂ)) ((deriv (deriv x) u i : ℝ) : ℂ) u :=
    ((hasDerivAt_pi.mp hdd.hasDerivAt) i).ofReal_comp
  have hone : iteratedDeriv 1 x = deriv x := iteratedDeriv_one
  have htwo : iteratedDeriv 2 x = deriv (deriv x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  refine ⟨?_, ?_⟩
  · rw [(hcoord u hu).deriv, Complex.norm_real]
    refine ((norm_le_pi_norm (deriv x u) i).trans ?_).trans (le_abs_self M)
    simpa [hone] using h1
  · rw [hfirst.deriv_eq, hsecond.deriv, Complex.norm_real]
    refine ((norm_le_pi_norm (deriv (deriv x) u) i).trans ?_).trans (le_abs_self M)
    simpa [htwo] using h2

/-- A slow real curve with the backgrounds of a weighted chart over the free path of a member of a controlled family, read on
a closed interval after the common start in a box inside the box room, is a real column controlled on the open
interval by the chart extension and the box room, with the jet bound of the curve and the constants of the family.
Source: `04-calculus.tex:36–57,101–127`; `08-mixed.tex:118–140,611–631,1285–1297`. -/
theorem MixedWeightedChart.curve_columnControlled_at (X : MixedWeightedChart word A)
    {Tag : Type} {P : PacketCore Tag F n b}
    {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (B : ControlledPacketTests F b₁ R₁ ι) (i : ι)
    {box : Set (ComplexSpace n)} (hbox : box ⊆ X.boxRoom) {M : ℝ} (x : ℝ → Space n) {a L : ℝ}
    (hstart : (B.test i).geometry.commonStart < a)
    (background : ∀ y ∈ P.realDomain, complexify (fun j => y (Fin.castAdd k j)) ∈ box →
      ∀ l, X.extension.background (complexify (fun j => y (Fin.castAdd k j))) l =
        (P.realBackgroundFunction y l : ℂ))
    (hcurve : ∀ u ∈ Icc a (a + L), RealCurveAt P (B.test i).path x box 2 M u) :
    SweepColumnControlled (X.baseExtension.restrict X.radius X.radius_pos) X.boxRoom (max B.commonBound |M|)
      B.polylogBound B.geometry_error (Ioo a (a + L)) ⟨(B.test i).path, (B.test i).geometry, x⟩ := by
  have hc (u : ℝ) (hu : u ∈ Ioo a (a + L)) := hcurve u (Ioo_subset_Icc_self hu)
  refine
    { window_open := isOpen_Ioo
      after := fun u hu => hstart.trans hu.1
      mem_box := fun u hu => hbox (hc u hu).inside
      background := fun u hu l => ?_
      smooth := fun u hu => by exact_mod_cast (hc u hu).smooth
      jets := fun u hu j => ?_
      background_deriv := fun u hu l =>
        (Hilbert16.Separation.abs_deriv_referenceBackground_le (A := B) i l (hstart.trans hu.1)).trans
          (le_max_left _ _)
      constant := (B.geometry_bound i).trans (le_max_left _ _)
      polylog := B.polylog_bound i
      error := fun u hu => B.geometry_error_bound i u (by rw [← (B.test i).geometry_backstep]; exact hu) }
  · have read := background _ (hc u hu).real_room (by
      simpa only [freePathInput, Fin.append_left] using (hc u hu).inside) l
    change X.extension.background (complexify (x u)) l = _
    rw [congrFun (hc u hu).background l]
    simpa only [freePathInput, Fin.append_left] using read
  · have hsmooth : ∀ v ∈ Ioo a (a + L), ContDiffAt ℝ 2 x v := fun v hv => by exact_mod_cast (hc v hv).smooth
    have h1 := (hc u hu).jets 1 one_pos (by norm_num)
    have h2 := (hc u hu).jets 2 two_pos le_rfl
    have hj := curve_coord_jets isOpen_Ioo hu hsmooth h1 h2 j
    have hM : |M| ≤ |max B.commonBound (|M|)| := (le_max_right _ _).trans (le_abs_self _)
    exact ⟨hj.1.trans hM, hj.2.trans hM⟩

/-- At the real points of the packet, the backgrounds of the extension are its ordinary coefficients. -/
theorem MixedWeightedChart.background_eq_real (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (y : Space (n + k)) (room : y ∈ ((X.jet array).toCore X.nodes_pos).realDomain) (l : Fin m) :
    X.extension.background (complexify (fun j => y (Fin.castAdd k j))) l =
      (((X.jet array).toCore X.nodes_pos).realBackgroundFunction y l : ℂ) :=
  X.extension.real_agreement _ room.1 l

/-- The weighted packet's own curves are controlled columns on the native box. -/
theorem MixedWeightedChart.curve_columnControlled (X : MixedWeightedChart word A) (array : PairedArray m n b)
    {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (B : ControlledPacketTests F b₁ R₁ ι) (i : ι)
    {box : Set (ComplexSpace n)} (hbox : box ⊆ X.boxRoom) {M : ℝ} (x : ℝ → Space n) {a L : ℝ}
    (hstart : (B.test i).geometry.commonStart < a)
    (hcurve : ∀ u ∈ Icc a (a + L), RealCurveAt ((X.jet array).toCore X.nodes_pos) (B.test i).path x box 2 M u) :
    SweepColumnControlled (X.baseExtension.restrict X.radius X.radius_pos) X.boxRoom (max B.commonBound |M|)
      B.polylogBound B.geometry_error (Ioo a (a + L)) ⟨(B.test i).path, (B.test i).geometry, x⟩ :=
  X.curve_columnControlled_at B i hbox x hstart (fun y hy _ l => X.background_eq_real array y hy l) hcurve

/-- A chart comparison is a rate or gap expression. -/
private theorem rateGap_of_chartComparison {e : RateExpression m × ℝ} (h : ChartComparison e) :
    RateGapExpression e.1 := by
  rcases h with ⟨j, hj⟩ | ⟨i, j, hij, hq⟩
  · exact Or.inl ⟨j, hj⟩
  · exact Or.inr (Or.inr (Or.inl ⟨i, j, hij, hq⟩))

/-- **The real sweeps of a weighted chart along the slow real curves of a frame with the same backgrounds.** For a weighted chart with the
pole sweeps along columns, the sweeps of the weighted labels of the working request of a request, read on the real
inputs, with their lattices and owner bands, have the far controls along every slow real curve over a tuned free path
in a compact box inside the box room.
Source: `08-mixed.tex:579–644,1285–1297,1510–1528`; `02-flags.tex:842–917`; `04-calculus.tex:101–127`. -/
def MixedWeightedChart.curveSweepsAt (X : MixedWeightedChart word A) (columns : X.ColumnSweeps)
    (array : PairedArray m n b) (R : PacketRequest m n k b) {Tag : Type} (P : PacketCore Tag F n b)
    (near : Set (ComplexSpace n)) (opened : IsOpen near) (contains : complexify b ∈ near)
    (sub : near ⊆ X.boxRoom)
    (background : ∀ y ∈ P.realDomain, complexify (fun j => y (Fin.castAdd k j)) ∈ near →
      ∀ l, X.extension.background (complexify (fun j => y (Fin.castAdd k j))) l =
        (P.realBackgroundFunction y l : ℂ)) : CurveSweeps P (X.CurveSweepIndex array R) where
  value c y := (X.poleLattices (X.charge (MixedWeightedChart.curveLabelAlpha c.1.1 c.1.2.1)) c.1.2.2.2.2
      c.1.1.2.val).multiple c.2 *
    ((X.poleRatio (X.charge (MixedWeightedChart.curveLabelAlpha c.1.1 c.1.2.1)) c.1.2.2.2.2).value
      ((X.basePres (X.charge (MixedWeightedChart.curveLabelAlpha c.1.1 c.1.2.1)) c.1.2.2.2.2).pointAt
        c.1.1.2.val (complexify y))).re
  owner c := c.1.1.2
  offset c := (X.poleLattices (X.charge (MixedWeightedChart.curveLabelAlpha c.1.1 c.1.2.1)) c.1.2.2.2.2
      c.1.1.2.val).offset c.2
  period c := (X.poleLattices (X.charge (MixedWeightedChart.curveLabelAlpha c.1.1 c.1.2.1)) c.1.2.2.2.2
      c.1.1.2.val).period c.2
  period_positive c := (X.poleLattices (X.charge (MixedWeightedChart.curveLabelAlpha c.1.1 c.1.2.1)) c.1.2.2.2.2
      c.1.1.2.val).period_positive c.2
  near := near
  near_open := opened
  near_mem := contains
  order := 2
  far := by
    classical
    intro n₁ b₁ R₁ ι B hjet _htaylor _htuned box _hboxc hsub M
    let σ := X.CurveSweepIndex array R
    let ν (c : σ) : ℝ := X.charge (MixedWeightedChart.curveLabelAlpha c.1.1 c.1.2.1)
    let hν (c : σ) : 0 ≤ ν c := c.1.2.2.2.2
    let owner (c : σ) : Fin m := c.1.1.2
    have hlead (c : σ) : X.lead < owner c := c.1.2.2.1.2.2.1
    have hbin (c : σ) : owner c ≤ X.binNode := c.1.2.2.2.1
    let M' : ℝ := max B.commonBound |M|
    choose Cs hCs0 hsweep using fun c : σ =>
      columns (ν c) (hν c) (owner c) (hlead c) (hbin c) M' B.polylogBound B.geometry_error
    choose Cd Hd hCd0 hHdChart hslope using fun c : σ =>
      X.column_slope (ν c) (hν c) (owner c) (hlead c) (hbin c) M' B.polylogBound B.geometry_error
    let Ctot : ℝ := ∑ c : σ, (Cs c + Cd c)
    have hCtot0 : 0 ≤ Ctot := Finset.sum_nonneg fun c _ => add_nonneg (hCs0 c) (hCd0 c)
    have hCle (c : σ) : Cs c + Cd c ≤ Ctot :=
      Finset.single_le_sum (f := fun c' => Cs c' + Cd c') (fun c' _ => add_nonneg (hCs0 c') (hCd0 c'))
        (Finset.mem_univ c)
    refine ⟨Ctot, hCtot0, fun Xv V => ?_⟩
    choose Hs hHsChart hHsBound using fun c : σ => hsweep c (max Xv 1) V
    let comps : List (RateExpression m × ℝ) :=
      (Finset.univ : Finset σ).toList.flatMap fun c => (Hs c).comparisons ++ (Hd c).comparisons
    have hmemHs (c : σ) : ∀ e ∈ (Hs c).comparisons, e ∈ comps := fun e he =>
      List.mem_flatMap.mpr ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c), List.mem_append_left _ he⟩
    have hmemHd (c : σ) : ∀ e ∈ (Hd c).comparisons, e ∈ comps := fun e he =>
      List.mem_flatMap.mpr ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c), List.mem_append_right _ he⟩
    refine ⟨⟨comps⟩, fun e he => ?_, ?_⟩
    · obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp he
      rcases List.mem_append.mp hc with h1 | h2
      · exact rateGap_of_chartComparison (hHsChart c e h1)
      · exact rateGap_of_chartComparison (hHdChart c e h2)
    intro i x a L hstart hcurve c s t hs ht
    let T : SweepColumn F n := ⟨(B.test i).path, (B.test i).geometry, x⟩
    have hT := X.curve_columnControlled_at B i (hsub.trans sub) x hstart
      (fun y hy hn => background y hy (hsub hn)) (fun u hu => (hcurve u hu).2)
    have hjetT : 2 ≤ T.geometry.jetOrder :=
      le_trans hjet (le_trans (Nat.le_add_right _ _) (B.test i).geometry_order)
    let s' : ℝ := (a + s) / 2
    let t' : ℝ := (t + (a + L)) / 2
    have hsub' : Icc s' (s' + (t' - s')) ⊆ Ioo a (a + L) := fun u hu => by
      have h1 := hu.1
      have h2 := hu.2
      dsimp only [s', t'] at h1 h2
      exact ⟨by linarith, by linarith⟩
    have hreadyS : ∀ u ∈ Icc s' (s' + (t' - s')), (Hs c).Ready T.path u := fun u hu e he =>
      (hcurve u (Ioo_subset_Icc_self (hsub' hu))).1 e (hmemHs c e he)
    obtain ⟨y, hy, hy', hyB⟩ := hHsBound c (Ioo a (a + L)) T hT hjetT c.2 s' (t' - s') hsub' hreadyS
    refine ⟨y, hy, hy', fun u hu => ?_⟩
    have huI : u ∈ Ioo s' (s' + (t' - s')) := by
      have h1 := hu.1
      have h2 := hu.2
      dsimp only [s', t']
      constructor <;> linarith
    have huO : u ∈ Ioo a (a + L) := hsub' (Ioo_subset_Icc_self huI)
    obtain ⟨hyeq, hyX, hyV, hyC⟩ := hyB u (Ioo_subset_Icc_self huI)
    have hpos : 0 < y u := lt_of_lt_of_le one_pos ((le_max_right Xv 1).trans hyX)
    have hstartP : T.path.start < u := lt_of_le_of_lt T.geometry.path_start (hT.after u huO)
    have hinput := SweepColumn.input_eq_complexify T hstartP
    have hev : y =ᶠ[𝓝 u] fun v : ℝ =>
        (X.poleLattices (ν c) (hν c) (owner c).val).multiple c.2 *
          ((X.poleRatio (ν c) (hν c)).value ((X.basePres (ν c) (hν c)).pointAt (owner c).val
            (T.input v))).re := by
      filter_upwards [isOpen_Ioo.mem_nhds huI] with v hv
      exact (hyB v (Ioo_subset_Icc_self hv)).1
    have hreadyD : (Hd c).Ready T.path u := fun e he =>
      (hcurve u (Ioo_subset_Icc_self huO)).1 e (hmemHd c e he)
    obtain ⟨_, hslopeU⟩ := hslope c (Ioo a (a + L)) T hT c.2 u huO hreadyD
    have hderiv : deriv y u = deriv (fun v : ℝ =>
        (X.poleLattices (ν c) (hν c) (owner c).val).multiple c.2 *
          ((X.poleRatio (ν c) (hν c)).value ((X.basePres (ν c) (hν c)).pointAt (owner c).val
            (T.input v))).re) u := hev.deriv_eq
    have hscale : 0 ≤ T.path.scale (owner c) u := (Real.exp_pos _).le
    have hrate : 0 ≤ T.path.rate (owner c) u := by
      have hroom : (T.geometry.room true (owner c)).start < u := by
        rw [T.geometry.common_start]
        exact hT.after u huO
      exact (T.geometry.rates_positive true (owner c) u hroom).le
    refine ⟨?_, (le_max_left Xv 1).trans hyX, hyV, ?_, ?_⟩
    · rw [hyeq, hinput]
    · refine hyC.trans ?_
      exact div_le_div_of_nonneg_right (le_trans (le_add_of_nonneg_right (hCd0 c)) (hCle c)) hpos.le
    · rw [hderiv]
      refine (le_abs_self _).trans (hslopeU.trans ?_)
      have hCd : Cd c ≤ Ctot := le_trans (le_add_of_nonneg_left (hCs0 c)) (hCle c)
      have := mul_le_mul_of_nonneg_right hCd hscale
      exact mul_le_mul_of_nonneg_right this hrate

/-- Use the native box and backgrounds for the sweeps of the weighted packet itself. -/
def MixedWeightedChart.curveSweeps (X : MixedWeightedChart word A) (columns : X.ColumnSweeps)
    (array : PairedArray m n b) (R : PacketRequest m n k b) :
    CurveSweeps ((X.jet array).toCore X.nodes_pos) (X.CurveSweepIndex array R) :=
  X.curveSweepsAt columns array R _ X.boxRoom X.boxRoom_open X.germ_mem_boxRoom subset_rfl
    (fun y hy _ l => X.background_eq_real array y hy l)

/-- The complex input of a test at a real point past its cut is the complexification of its real source input. -/
theorem PacketTest.input_eq_complexify_realSource {W : PacketRequest m n k b} (T : PacketTest F n b W) {v : ℝ}
    (cut : T.workingAnchor - W.backstep < v) :
    T.input (v : ℂ) = complexify (packetRealSourcePath T v) := by
  have admitted : (v : ℂ) ∈ T.ordinary.domain :=
    (T.room_ordinary_range (T.root_ray_of_cut_lt ⟨0, T.path.smallestNode.pos⟩ rfl true cut)).1
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · have known := congrFun (T.ordinary.real_agreement v admitted) l
    simpa only [packetRealSourcePath, PacketTest.input, Fin.append_left, complexify] using known
  · simp only [packetRealSourcePath, PacketTest.input, Fin.append_right, complexify]
    have him : (T.path.freeLog (v : ℂ) l).im = 0 := T.path.freeLog_real v (T.path_backstep.trans_lt cut) l
    have hz : T.path.freeLog (v : ℂ) l = ((T.path.freeLog (v : ℂ) l).re : ℂ) :=
      Complex.ext (by simp) (by simp [him])
    rw [hz, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- At a real point past the cut of a test, a sweep of the weighted chart read at the real source input of the test is
the pole ratio of its label at the input of the test, times its multiple. -/
theorem MixedWeightedChart.curveSweeps_value_realSource (X : MixedWeightedChart word A) (columns : X.ColumnSweeps)
    (array : PairedArray m n b) (R : PacketRequest m n k b) {W : PacketRequest m n k b} (T : PacketTest F n b W)
    {v : ℝ} (cut : T.workingAnchor - W.backstep < v) (c : X.CurveSweepIndex array R) :
    (X.curveSweeps columns array R).value c (packetRealSourcePath T v) =
      (X.poleLattices (X.charge (MixedWeightedChart.curveLabelAlpha c.1.1 c.1.2.1)) c.1.2.2.2.2
          c.1.1.2.val).multiple c.2 *
        ((X.poleRatio (X.charge (MixedWeightedChart.curveLabelAlpha c.1.1 c.1.2.1)) c.1.2.2.2.2).value
          ((X.basePres (X.charge (MixedWeightedChart.curveLabelAlpha c.1.1 c.1.2.1)) c.1.2.2.2.2).pointAt
            c.1.1.2.val (T.input (v : ℂ)))).re := by
  rw [PacketTest.input_eq_complexify_realSource T cut]
  rfl

/-- **The weighted labels are safe where the sweeps are.** If the real source input of a test past its cut is
`2δ`-safe for the sweeps of the weighted chart whose owners a predicate chooses, then for every weighted label of the
working request up to the bin node on a chosen band, the pole ratio at the input of the test, times each multiple, is
at distance at least `2δ` from each point of its lattice. With the predicate true this is every weighted label; with
the predicate `· = j` the labels of band `j`.
Source: `08-mixed.tex:579–644,1285–1297`; `03-separation.tex:149–172`. -/
theorem MixedWeightedChart.curveSweeps_safe_labels (X : MixedWeightedChart word A) (columns : X.ColumnSweeps)
    (array : PairedArray m n b) (R : PacketRequest m n k b) {W : PacketRequest m n k b} (T : PacketTest F n b W)
    {v δ : ℝ} (cut : T.workingAnchor - W.backstep < v) (chosen : Fin m → Prop)
    (safe : packetRealSourcePath T v ∈
      (X.curveSweeps columns array R).SafeFor (fun c => chosen ((X.curveSweeps columns array R).owner c)) δ) :
    ∀ sign (j : Fin m) (α : Space j.val), (sign, ⟨j.castSucc, α⟩) ∈ (X.plan array R).working.labels →
      X.LabelWeighted array sign j α → j ≤ X.binNode → chosen j → ∀ (hν : 0 ≤ X.charge α)
        (l : Fin (X.poleLattices _ hν j.val).count) (q : ℤ),
        2 * δ ≤ |(X.poleLattices _ hν j.val).multiple l *
            ((X.poleRatio _ hν).value ((X.basePres _ hν).pointAt j.val (T.input (v : ℂ)))).re -
          ((X.poleLattices _ hν j.val).offset l + (X.poleLattices _ hν j.val).period l * q)| := by
  intro sign j α hmem hw hbin hch hν l q
  let c : X.CurveSweepIndex array R := ⟨⟨(⟨(sign, ⟨j.castSucc, α⟩), mem_requestedMainLabels.mpr (Or.inl hmem)⟩, j), rfl, hw, hbin, hν⟩, l⟩
  simp only [CurveSweeps.SafeFor, Set.mem_ofPred_eq] at safe
  have h := safe c hch q
  rw [MixedWeightedChart.curveSweeps_value_realSource X columns array R T cut c] at h
  exact h

#print axioms MixedWeightedChart.curveSweepsAt
#print axioms MixedWeightedChart.curveSweeps
#print axioms PacketTest.input_eq_complexify_realSource
#print axioms MixedWeightedChart.curveSweeps_value_realSource
#print axioms MixedWeightedChart.curveSweeps_safe_labels

end Hilbert16.MixedLayers
