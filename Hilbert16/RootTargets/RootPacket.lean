import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.Tuple.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.TriangularAnalytic
import Hilbert16.RootTargets.RootEvaluation
import Hilbert16.RootTargets.RootFormula
import Hilbert16.RootTargets.RootGeometry
/-
The first-band coupled packet is the raw root jet.

The packet input is holomorphic, the raw root representative agrees with a
central representative, and the empty jet of that representative is therefore
holomorphic on the coupled domain. Its real anti-Cauchy–Riemann defect
vanishes. No index precedes the first band, so every join field is vacuous
and the source family is empty.
Source: 03-separation.tex:114–120,174–205,270–294; 04-calculus.tex:90–109.
-/
noncomputable section

namespace Hilbert16.RootTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTest F n b R}

/-- Ordinary coordinates and free logarithms are holomorphic, hence so is
the packet input. -/
theorem packetInput_analytic {z : ℂ}
    (hord : z ∈ T.ordinary.domain) (hpath : z ∈ T.path.domain) :
    AnalyticAt ℂ T.input z := by
  rw [analyticAt_pi_iff]
  intro i
  refine Fin.addCases (fun a => ?_) (fun c => ?_) i
  · apply AnalyticAt.congr (analyticAt_pi_iff.mp (T.ordinary.holomorphic z hord) a)
    apply EventuallyEq.of_eq
    ext w
    simp [PacketTest.input, Fin.append_left]
  · apply AnalyticAt.congr
      ((analyticAt_pi_iff.mp (T.path.freeLog_analytic z hpath) c).cexp')
    apply EventuallyEq.of_eq
    ext w
    simp [PacketTest.input, Fin.append_right]

/-- A complex-differentiable function has zero real anti-Cauchy–Riemann defect. -/
theorem holomorphic_coordinate_defect {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1 = 0 := by
  simp only [hf.fderiv_restrictScalars ℝ]
  change (fderiv ℂ f z) Complex.I - Complex.I * (fderiv ℂ f z) 1 = 0
  have hI := (fderiv ℂ f z).map_smul Complex.I (1 : ℂ)
  simpa only [smul_eq_mul, mul_one, sub_eq_zero] using hI

/-- On the first-band coupled domain the formula jet is the raw root jet, and
that jet is holomorphic. -/
theorem rootCoupledFormulaEvaluation_analyticAt (E : PacketEvaluation C T) (sign : Bool)
    {p : Fin m} (hp : p.val = 0) (ell : Space m)
    (hraw : (T.geometry.room sign p).domain ⊆
      E.domain sign ⟨p.castSucc, prefixCoefficients ell p⟩)
    {z : ℂ} (hz : z ∈ coupledDomain T.geometry sign p) :
    AnalyticAt ℂ ((rootCoupledFormulaEvaluation E sign hp ell hraw).jet []) z := by
  have hlabel : (⟨p.castSucc, prefixCoefficients ell p⟩ : PacketLabel m) =
      PacketLabel.root m := zero_band_raw_label hp ell
  have hzroom : z ∈ (T.geometry.room sign p).domain := by
    rw [coupledDomain_eq_below_side T.geometry sign hp] at hz
    exact hz.1
  have hrootdom : z ∈ E.domain sign (PacketLabel.root m) := by
    rw [← hlabel]
    exact hraw hzroom
  obtain ⟨W, r, hW, hzW, -, hloc⟩ :=
    (E.raw sign (PacketLabel.root m)).locally_represented z hrootdom
  have hopen : IsOpen (W ∩ coupledDomain T.geometry sign p) :=
    hW.inter (isOpen_coupledDomain_root T.geometry sign hp)
  have hzU : z ∈ W ∩ coupledDomain T.geometry sign p := ⟨hzW, hz⟩
  have hagree : (E.raw sign (PacketLabel.root m)).jet [] =ᶠ[𝓝 z]
      fun w => (C.raw sign (PacketLabel.root m)).value r (T.input w) := by
    filter_upwards [hopen.mem_nhds hzU] with w hw
    have hwroom : w ∈ (T.geometry.room sign p).domain := by
      rw [coupledDomain_eq_below_side T.geometry sign hp] at hw
      exact hw.2.1
    have hwD : w ∈ E.domain sign (PacketLabel.root m) := by
      rw [← hlabel]
      exact hraw hwroom
    exact (hloc w ⟨hw.1, hwD⟩).2 []
  have hin : T.input z ∈ (C.raw sign (PacketLabel.root m)).domain r :=
    (hloc z ⟨hzW, hrootdom⟩).1
  have hrep : AnalyticAt ℂ
      ((C.raw sign (PacketLabel.root m)).value r ∘ T.input) z :=
    (raw_root_analytic C.toPacketAtlas sign r (T.input z) hin).comp
      (packetInput_analytic (T.room_ordinary_range hzroom).1
        (T.geometry.path_domain sign p hzroom))
  have hroot : AnalyticAt ℂ ((E.raw sign (PacketLabel.root m)).jet []) z :=
    hrep.congr hagree.symm
  have hfun : (rootCoupledFormulaEvaluation E sign hp ell hraw).jet [] =
      (E.raw sign (PacketLabel.root m)).jet [] := by
    funext w
    rw [rootCoupledFormulaEvaluation_jet, hlabel]
  exact hroot.congr hfun.symm.eventuallyEq

/-- The raw root jet itself is holomorphic on the first-band coupled domain. -/
theorem root_raw_jet_analyticAt (E : PacketEvaluation C T) (sign : Bool)
    {p : Fin m} (hp : p.val = 0)
    (hraw : (T.geometry.room sign p).domain ⊆ E.domain sign (PacketLabel.root m))
    {z : ℂ} (hz : z ∈ coupledDomain T.geometry sign p) :
    AnalyticAt ℂ ((E.raw sign (PacketLabel.root m)).jet []) z := by
  have hrawLabel : (T.geometry.room sign p).domain ⊆
      E.domain sign ⟨p.castSucc, prefixCoefficients (0 : Space m) p⟩ := by
    rw [zero_band_raw_label hp (0 : Space m)]
    exact hraw
  have hAn := rootCoupledFormulaEvaluation_analyticAt E sign hp (0 : Space m) hrawLabel hz
  have hfun : (rootCoupledFormulaEvaluation E sign hp (0 : Space m) hrawLabel).jet [] =
      (E.raw sign (PacketLabel.root m)).jet [] := by
    funext w
    rw [rootCoupledFormulaEvaluation_jet, zero_band_raw_label hp (0 : Space m)]
  exact hAn.congr hfun.eventuallyEq

/-- The raw root jet is holomorphic at each point of the first-band coupled domain where the
evaluation represents the raw root. Source: 03-separation.tex:91–112,270–294. -/
theorem root_raw_jet_analyticAt_of_mem (E : PacketEvaluation C T) (sign : Bool)
    {p : Fin m} (hp : p.val = 0) {z : ℂ} (hz : z ∈ coupledDomain T.geometry sign p)
    (hzD : z ∈ E.domain sign (PacketLabel.root m)) :
    AnalyticAt ℂ ((E.raw sign (PacketLabel.root m)).jet []) z := by
  have hzroom : z ∈ (T.geometry.room sign p).domain := by
    rw [coupledDomain_eq_below_side T.geometry sign hp] at hz
    exact hz.1
  obtain ⟨W, r, hW, hzW, -, hloc⟩ :=
    (E.raw sign (PacketLabel.root m)).locally_represented z hzD
  have hopen : IsOpen (W ∩ E.domain sign (PacketLabel.root m)) :=
    hW.inter (E.domain_open sign (PacketLabel.root m))
  have hagree : (E.raw sign (PacketLabel.root m)).jet [] =ᶠ[𝓝 z]
      fun w => (C.raw sign (PacketLabel.root m)).value r (T.input w) := by
    filter_upwards [hopen.mem_nhds ⟨hzW, hzD⟩] with w hw
    exact (hloc w hw).2 []
  have hin : T.input z ∈ (C.raw sign (PacketLabel.root m)).domain r :=
    (hloc z ⟨hzW, hzD⟩).1
  have hrep : AnalyticAt ℂ
      ((C.raw sign (PacketLabel.root m)).value r ∘ T.input) z :=
    (raw_root_analytic C.toPacketAtlas sign r (T.input z) hin).comp
      (packetInput_analytic (T.room_ordinary_range hzroom).1
        (T.geometry.path_domain sign p hzroom))
  exact hrep.congr hagree.symm

/-- Moving the piece index of a restricted evaluation back to the first band does not change
recorded jets. -/
theorem formulaEvaluation_jet_of_index_on {E : PacketEvaluation C T} {sign : Bool}
    {p j : Fin m} (ell : Space m) (h : j = p)
    (Ev : FormulaEvaluation E (coupledFormula sign p p ell)
      ((T.geometry.room sign p).domain ∩ E.domain sign ⟨p.castSucc, prefixCoefficients ell p⟩))
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (Eq.ndrec (motive := fun x =>
        FormulaEvaluation E (coupledFormula sign x p ell)
          ((T.geometry.room sign x).domain ∩
            E.domain sign ⟨x.castSucc, prefixCoefficients ell x⟩))
      Ev h.symm).jet word z = Ev.jet word z := by
  subst h
  rfl

/-- Moving the piece index back to the first band does not change recorded jets. -/
theorem formulaEvaluation_jet_of_index {E : PacketEvaluation C T} {sign : Bool}
    {p j : Fin m} (ell : Space m)
    (h : j = p)
    (Ev : FormulaEvaluation E (coupledFormula sign p p ell) (T.geometry.room sign p).domain)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (Eq.ndrec (motive := fun x =>
        FormulaEvaluation E (coupledFormula sign x p ell) (T.geometry.room sign x).domain)
      Ev h.symm).jet word z = Ev.jet word z := by
  subst h
  rfl

/-- First-band scales are real-smooth on the coupled domain. -/
theorem root_scale_contDiffOn (sign : Bool) {p : Fin m} (hp : p.val = 0) (l : Fin m) :
    ContDiffOn ℝ 1 ((T.geometry.determination sign p).scale l)
      (coupledDomain T.geometry sign p) := by
  have hsub : coupledDomain T.geometry sign p ⊆ (T.geometry.determination sign p).domain := by
    intro z hz
    rw [coupledDomain_eq_below_side T.geometry sign hp] at hz
    exact T.geometry.domain_inside sign p hz.1
  have hlog := (T.geometry.determination sign p).logarithm_smooth l
  have hscale : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => Complex.exp ((T.geometry.determination sign p).logarithm l z))
      (T.geometry.determination sign p).domain :=
    (Complex.contDiff_exp (𝕜 := ℝ) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).comp_contDiffOn hlog
  unfold BandDetermination.scale
  exact (hscale.of_le (by simp : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).mono hsub

/-- The zero-prefix formula on the first-band room. -/
def rootBandFormulaEvaluation (E : PacketEvaluation C T) (sign : Bool)
    {p : Fin m} (hp : p.val = 0)
    (hraw : (T.geometry.room sign p).domain ⊆ E.domain sign (PacketLabel.root m)) :
    FormulaEvaluation E (coupledFormula sign p p (0 : Space m))
      (T.geometry.room sign p).domain :=
  rootCoupledFormulaEvaluation E sign hp (0 : Space m) (by
    rw [zero_band_raw_label hp (0 : Space m)]
    exact hraw)

/-- The zero-prefix formula jet is the raw root jet. -/
theorem rootBandFormulaEvaluation_jet_apply (E : PacketEvaluation C T) (sign : Bool)
    {p : Fin m} (hp : p.val = 0)
    (hraw : (T.geometry.room sign p).domain ⊆ E.domain sign (PacketLabel.root m))
    (z : ℂ) :
    (rootBandFormulaEvaluation E sign hp hraw).jet [] z =
      (E.raw sign (PacketLabel.root m)).jet [] z := by
  unfold rootBandFormulaEvaluation
  rw [rootCoupledFormulaEvaluation_jet, zero_band_raw_label hp (0 : Space m)]

/-- The two lateral raw root jets agree wherever the evaluation represents both: they share the
central representative and the root lift. Source: 03-separation.tex:114–120,270–294. -/
theorem root_raw_jets_eq_of_mem (E : PacketEvaluation C T) {z : ℂ}
    (htrue : z ∈ E.domain true (PacketLabel.root m))
    (hfalse : z ∈ E.domain false (PacketLabel.root m)) :
    (E.raw true (PacketLabel.root m)).jet [] z = (E.raw false (PacketLabel.root m)).jet [] z := by
  have hlabel : (⟨C.firstBand.castSucc, prefixCoefficients (0 : Space m) C.firstBand⟩ :
      PacketLabel m) = PacketLabel.root m := zero_band_raw_label C.firstBand_zero (0 : Space m)
  have hleft : (E.raw true (PacketLabel.root m)).lift = E.lift true C.firstBand := by
    rw [← hlabel]
    exact E.raw_lift true C.firstBand (prefixCoefficients (0 : Space m) C.firstBand)
  have hright : (E.raw false (PacketLabel.root m)).lift = E.lift false C.firstBand := by
    rw [← hlabel]
    exact E.raw_lift false C.firstBand (prefixCoefficients (0 : Space m) C.firstBand)
  have hlift := hleft.trans (E.root_lifts.trans hright.symm)
  obtain ⟨W, r, _, hzW, hr, hl⟩ := (E.raw true (PacketLabel.root m)).locally_represented z htrue
  obtain ⟨W', r', _, hzW', hr', hl'⟩ :=
    (E.raw false (PacketLabel.root m)).locally_represented z hfalse
  obtain ⟨hx, hv⟩ := hl z ⟨hzW, htrue⟩
  obtain ⟨hx', hv'⟩ := hl' z ⟨hzW', hfalse⟩
  obtain ⟨s⟩ := C.toPacketAtlas.root_coverage true r (T.input z) hx
  obtain ⟨s'⟩ := C.toPacketAtlas.root_coverage false r' (T.input z) hx'
  have htag : C.toPacketAtlas.central.tag s.representative =
      C.toPacketAtlas.central.tag s'.representative :=
    s.same_lift.trans (hr.trans (hlift.trans (hr'.symm.trans s'.same_lift.symm)))
  calc
    (E.raw true (PacketLabel.root m)).jet [] z =
        (C.toPacketAtlas.raw true (PacketLabel.root m)).value r (T.input z) := hv []
    _ = s.value := C.toPacketAtlas.root_identity true _ _ ⟨r, hx, rfl⟩ s
    _ = s'.value := C.toPacketAtlas.central.overlap _ _ htag ⟨s.contains, s'.contains⟩
    _ = (C.toPacketAtlas.raw false (PacketLabel.root m)).value r' (T.input z) :=
      (C.toPacketAtlas.root_identity false _ _ ⟨r', hx', rfl⟩ s').symm
    _ = (E.raw false (PacketLabel.root m)).jet [] z := (hv' []).symm

open Classical in
/-- The first-band coupled value: the upper raw root jet where the evaluation represents it, the
lower one elsewhere. Both lateral packets use this one function.
Source: 03-separation.tex:114–120,270–294. -/
noncomputable def rootValue (E : PacketEvaluation C T) (z : ℂ) : ℂ :=
  if z ∈ E.domain true (PacketLabel.root m) then (E.raw true (PacketLabel.root m)).jet [] z
  else (E.raw false (PacketLabel.root m)).jet [] z

/-- Where the evaluation represents a lateral raw root, the first-band value is its jet. -/
theorem rootValue_eq (E : PacketEvaluation C T) {sign : Bool} {z : ℂ}
    (hz : z ∈ E.domain sign (PacketLabel.root m)) :
    rootValue E z = (E.raw sign (PacketLabel.root m)).jet [] z := by
  unfold rootValue
  cases sign with
  | true => rw [if_pos hz]
  | false =>
    split_ifs with ht
    · exact root_raw_jets_eq_of_mem E ht hz
    · rfl

/-- The first-band value is holomorphic at each point of a lateral coupled domain where the
evaluation represents that raw root. -/
theorem rootValue_analyticAt (E : PacketEvaluation C T) {sign : Bool} {p : Fin m}
    (hp : p.val = 0) {z : ℂ} (hz : z ∈ coupledDomain T.geometry sign p)
    (hzD : z ∈ E.domain sign (PacketLabel.root m)) : AnalyticAt ℂ (rootValue E) z := by
  have heq : (E.raw sign (PacketLabel.root m)).jet [] =ᶠ[𝓝 z] rootValue E := by
    filter_upwards [(E.domain_open sign (PacketLabel.root m)).mem_nhds hzD] with w hw
    exact (rootValue_eq E hw).symm
  exact (root_raw_jet_analyticAt_of_mem E sign hp hz hzD).congr heq

/-- One first-band coupling: the value is the first-band raw root value, joins do not occur,
and the source sum is empty. The evaluation represents the raw root on the admitted band.
Source: 03-separation.tex:91–112,270–294. -/
def rootCoupledPacket (E : PacketEvaluation C T) (sign : Bool) {p : Fin m}
    (hp : p.val = 0) (H : RateThreshold m)
    (hcover : ∀ z ∈ T.admittedRegion H sign p .band, z ∈ E.domain sign (PacketLabel.root m)) :
    CoupledPacket E sign p (0 : Space m) H :=
  let Ev := rootCoupledFormulaEvaluationOn E sign hp (0 : Space m)
  have hdom : ∀ z ∈ coupledDomain T.geometry sign p, T.InWindow H z.re →
      z ∈ E.domain sign (PacketLabel.root m) := fun z hz hwin => by
    rw [coupledDomain_eq_below_side T.geometry sign hp] at hz
    exact hcover z ⟨⟨hz.1, hz.2.le⟩, hwin⟩
  have hjet : ∀ z, Ev.jet [] z = (E.raw sign (PacketLabel.root m)).jet [] z := fun z => by
    rw [rootCoupledFormulaEvaluationOn_jet, zero_band_raw_label hp (0 : Space m)]
  { normalization_dominance :=
      root_normalization_dominance T.geometry (0 : Space m) (fun _ => rfl)
    piece := fun j hj =>
      Eq.ndrec (motive := fun x =>
          FormulaEvaluation E (coupledFormula sign x p (0 : Space m))
            ((T.geometry.room sign x).domain ∩
              E.domain sign ⟨x.castSucc, prefixCoefficients (0 : Space m) x⟩))
        Ev (eq_of_le_root hp hj).symm
    piece_domain := by
      intro j hj z hz _
      have heq : j = p := eq_of_le_root hp hj
      rw [heq] at hz ⊢
      rw [zero_band_raw_label hp (0 : Space m)]
      exact hcover z hz
    value := rootValue E
    smooth := fun z hz hwin =>
      ((rootValue_analyticAt E hp hz (hdom z hz hwin)).restrictScalars (𝕜 := ℝ)).contDiffAt
    central_holomorphic := fun z hz hwin => rootValue_analyticAt E hp hz.2 (hdom z hz.2 hwin)
    interior_identity := by
      intro j hj z _ hz hwin
      rw [formulaEvaluation_jet_of_index_on (0 : Space m) (eq_of_le_root hp hj) Ev [] z]
      exact (rootValue_eq E (hdom z hz hwin)).trans (hjet z).symm
    closed_interior_local := by
      intro j hj z _ hz hwin
      filter_upwards [(E.domain_open sign (PacketLabel.root m)).mem_nhds (hdom z hz hwin)]
        with w hw
      rw [formulaEvaluation_jet_of_index_on (0 : Space m) (eq_of_le_root hp hj) Ev [] w]
      exact (rootValue_eq E hw).trans (hjet w).symm
    joinRule := fun j hj => (not_lt_root hp hj).elim
    join_left := fun j hj => (not_lt_root hp hj).elim
    join_right := fun j hj => (not_lt_root hp hj).elim
    interpolation := fun j hj => (not_lt_root hp hj).elim
    rate := fun l => (T.geometry.determination sign p).scale l
    rate_smooth := fun l _ => root_scale_contDiffOn sign hp l
    rate_piece := by
      intro j hj l z _ _ _
      have heq : j = p := eq_of_le_root hp hj
      subst heq
      rfl
    rate_interpolation := fun j hj => (not_lt_root hp hj).elim
    closed_rate_local := by
      intro j hj l z _ _ _
      have heq : j = p := eq_of_le_root hp hj
      subst heq
      exact EventuallyEq.refl _ _
    cover := fun z hz => root_coupled_cover T.geometry sign hp hz
    joinConstant := 1
    joinConstant_positive := zero_lt_one
    joinPrecision := 1
    joinPrecision_positive := zero_lt_one
    join_error := fun j hj => (not_lt_root hp hj).elim
    sourceCount := 0
    sourceBand := Fin.elim0
    sourceBand_le := fun q => nomatch q
    source := fun q => nomatch q
    source_in_band := fun q => nomatch q
    source_stops_at_join := fun q => nomatch q
    exact_defect := by
      intro z hz hwin
      have hzero := holomorphic_coordinate_defect
        ((rootValue_analyticAt E hp hz (hdom z hz hwin)).differentiableAt)
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact hzero }

#print axioms packetInput_analytic
#print axioms holomorphic_coordinate_defect
#print axioms rootCoupledFormulaEvaluation_analyticAt
#print axioms root_raw_jet_analyticAt
#print axioms formulaEvaluation_jet_of_index
#print axioms rootBandFormulaEvaluation_jet_apply
#print axioms root_scale_contDiffOn
#print axioms root_raw_jet_analyticAt_of_mem
#print axioms formulaEvaluation_jet_of_index_on
#print axioms root_raw_jets_eq_of_mem
#print axioms rootValue_eq
#print axioms rootValue_analyticAt
#print axioms rootCoupledPacket

end Hilbert16.RootTargets
