import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.NumericalRawSourceLoss
import Hilbert16.Retest.FormalArray
/-!
# Full packet bounds of a chart core from raw-label bounds
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

section Helpers

open scoped Topology

private lemma complexIndependentJet_zero' (w : List (ComplexDerivativeSlot n)) :
    complexIndependentJet w (fun _ : ComplexSpace n => (0 : ℂ)) = 0 := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    rw [complexIndependentJet, ih]
    funext x
    show (fderiv ℝ (fun _ : ComplexSpace n => (0 : ℂ)) x)
      (Pi.single s.1 (if s.2 then Complex.I else 1)) = 0
    have h0 : fderiv ℝ (fun _ : ComplexSpace n => (0 : ℂ)) x = 0 := fderiv_const_apply 0
    rw [h0]
    simp

private lemma complexIndependentJet_zero_general {d : ℕ}
    (w : List (ComplexDerivativeSlot d)) :
    complexIndependentJet w (0 : ComplexSpace d → ℂ) = 0 := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    funext x
    change fderiv ℝ (complexIndependentJet rest (0 : ComplexSpace d → ℂ)) x _ = 0
    rw [ih]
    change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
    rw [fderiv_const_apply]
    rfl

/-- The ordinary-part projection as a complex-linear map. -/
private noncomputable def ordinaryPartCLM (n k : ℕ) : ComplexSpace (n + k) →L[ℂ] ComplexSpace n :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd k j)

private lemma ordinaryPartCLM_apply (x : ComplexSpace (n + k)) :
    ordinaryPartCLM n k x = complexOrdinaryPart x := by
  funext j
  simp only [ordinaryPartCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
    complexOrdinaryPart]

private lemma ordinaryPartCLM_single_castAdd (j : Fin n) (c : ℂ) :
    ordinaryPartCLM n k (Pi.single (Fin.castAdd k j) c) = Pi.single j c := by
  funext i
  rw [congrFun (ordinaryPartCLM_apply (Pi.single (Fin.castAdd k j) c)) i]
  simp only [complexOrdinaryPart]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Fin.castAdd_inj]

private lemma ordinaryPartCLM_single_natAdd (i : Fin k) (c : ℂ) :
    ordinaryPartCLM n k (Pi.single (Fin.natAdd n i) c) = 0 := by
  funext j
  rw [congrFun (ordinaryPartCLM_apply (Pi.single (Fin.natAdd n i) c)) j]
  simp only [complexOrdinaryPart, Pi.zero_apply]
  have hne : (Fin.castAdd k j).val ≠ (Fin.natAdd n i).val := by
    have := j.isLt
    simp [Fin.natAdd]
    omega
  have hne' : Fin.castAdd k j ≠ Fin.natAdd n i := fun h => hne (congrArg Fin.val h)
  simp [Pi.single_eq_of_ne, hne']

/-- The formal factor of a jet of `H ∘ complexOrdinaryPart` in ordinary coordinates. -/
private noncomputable def jetFactor (H : ComplexSpace n → ℂ) :
    List (ComplexDerivativeSlot (n + k)) → ComplexSpace n → ℂ
  | [] => H
  | (i, b) :: rest =>
      if h : i.val < n then
        fun y => fderiv ℂ (jetFactor H rest) y
          (Pi.single ⟨i.val, h⟩ (if b then Complex.I else 1))
      else fun _ => 0

private lemma jetFactor_eq_pos {H : ComplexSpace n → ℂ} {i : Fin (n + k)} {b : Bool}
    {rest : List (ComplexDerivativeSlot (n + k))} {x : ComplexSpace n} (hlt : i.val < n) :
    jetFactor H ((i, b) :: rest) x =
      fderiv ℂ (jetFactor H rest) x (Pi.single ⟨i.val, hlt⟩ (if b then Complex.I else 1)) := by
  simp only [jetFactor, dif_pos hlt]

private lemma jetFactor_eq_castAdd {H : ComplexSpace n → ℂ} {j : Fin n} {b : Bool}
    {rest : List (ComplexDerivativeSlot (n + k))} {x : ComplexSpace n} :
    jetFactor H ((Fin.castAdd k j, b) :: rest) x =
      fderiv ℂ (jetFactor H rest) x (Pi.single j (if b then Complex.I else 1)) := by
  have h := jetFactor_eq_pos (H := H) (b := b) (i := Fin.castAdd k j) (rest := rest) (x := x)
    (by simpa using j.isLt)
  simpa using h

private lemma jetFactor_eq_neg {H : ComplexSpace n → ℂ} {i : Fin (n + k)} {b : Bool}
    {rest : List (ComplexDerivativeSlot (n + k))} {x : ComplexSpace n} (hlt : ¬ i.val < n) :
    jetFactor H ((i, b) :: rest) x = 0 := by
  simp only [jetFactor, dif_neg hlt]

private lemma analyticOnNhd_jetFactor {H : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hH : AnalyticOnNhd ℂ H U) (w : List (ComplexDerivativeSlot (n + k))) :
    AnalyticOnNhd ℂ (jetFactor H w) U := by
  induction w with
  | nil => simpa [jetFactor] using hH
  | cons s rest ih =>
    obtain ⟨i, b⟩ := s
    by_cases h : i.val < n
    · rw [jetFactor, dif_pos h]
      set v : ComplexSpace n := Pi.single ⟨i.val, h⟩ (if b then Complex.I else 1) with hv
      have hfd : AnalyticOnNhd ℂ (fun y => fderiv ℂ (jetFactor H rest) y) U := ih.fderiv
      have hev : AnalyticOnNhd ℂ (fun L : ComplexSpace n →L[ℂ] ℂ => L v) univ :=
        ContinuousLinearMap.analyticOnNhd ((ContinuousLinearMap.apply ℂ ℂ) v) univ
      have hcomp := hev.comp hfd (fun _ _ => Set.mem_univ _)
      exact hcomp
    · rw [jetFactor, dif_neg h]
      exact analyticOnNhd_const

private lemma continuous_complexOrdinaryPart :
    Continuous (fun x : ComplexSpace (n + k) => complexOrdinaryPart x) :=
  continuous_pi fun j => continuous_apply _

private lemma analyticAt_complexOrdinaryPart (x : ComplexSpace (n + k)) :
    AnalyticAt ℂ (fun y : ComplexSpace (n + k) => complexOrdinaryPart y) x := by
  have h : (fun y : ComplexSpace (n + k) => complexOrdinaryPart y) =
      fun y => ordinaryPartCLM n k y := by
    funext y; rw [ordinaryPartCLM_apply]
  rw [h]
  exact (ordinaryPartCLM n k).analyticAt x

private lemma fderiv_complexOrdinaryPart (x : ComplexSpace (n + k)) :
    fderiv ℝ (fun y : ComplexSpace (n + k) => complexOrdinaryPart y) x =
      (ordinaryPartCLM n k).restrictScalars ℝ := by
  have h : (fun y : ComplexSpace (n + k) => complexOrdinaryPart y) =
      fun y => (ordinaryPartCLM n k).restrictScalars ℝ y := by
    funext y; exact ordinaryPartCLM_apply y
  rw [h]
  exact ContinuousLinearMap.fderiv _

private lemma jetFactor_spec {H : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hH : AnalyticOnNhd ℂ H U) (hU : IsOpen U) {x : ComplexSpace (n + k)}
    (hx : complexOrdinaryPart x ∈ U)
    (w : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet w (fun y => H (complexOrdinaryPart y)) x =
      jetFactor H w (complexOrdinaryPart x) := by
  induction w generalizing x with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨i, b⟩ := s
    have hopen : IsOpen {y : ComplexSpace (n + k) | complexOrdinaryPart y ∈ U} :=
      hU.preimage continuous_complexOrdinaryPart
    have hfun : complexIndependentJet rest (fun y => H (complexOrdinaryPart y)) =ᶠ[𝓝 x]
        (fun y => jetFactor H rest (complexOrdinaryPart y)) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact ih hy
    rw [complexIndependentJet]
    change (fderiv ℝ (complexIndependentJet rest (fun y => H (complexOrdinaryPart y))) x)
      (Pi.single i (if b then Complex.I else 1)) =
        jetFactor H ((i, b) :: rest) (complexOrdinaryPart x)
    rw [hfun.fderiv_eq]
    have hcomp : AnalyticAt ℂ (fun y => jetFactor H rest (complexOrdinaryPart y)) x :=
      (analyticOnNhd_jetFactor hH rest (complexOrdinaryPart x) hx).comp (analyticAt_complexOrdinaryPart x)
    have hd : DifferentiableAt ℝ (fun y => jetFactor H rest (complexOrdinaryPart y)) x :=
      hcomp.differentiableAt.restrictScalars ℝ
    have hp : DifferentiableAt ℝ (fun y : ComplexSpace (n + k) => complexOrdinaryPart y) x :=
      (analyticAt_complexOrdinaryPart x).differentiableAt.restrictScalars ℝ
    have hJc : DifferentiableAt ℂ (jetFactor H rest) (complexOrdinaryPart x) :=
      (analyticOnNhd_jetFactor hH rest (complexOrdinaryPart x) hx).differentiableAt
    have hchain : fderiv ℝ (fun y => jetFactor H rest (complexOrdinaryPart y)) x =
        ((fderiv ℂ (jetFactor H rest) (complexOrdinaryPart x)).restrictScalars ℝ).comp
          ((ordinaryPartCLM n k).restrictScalars ℝ) := by
      have hP : HasFDerivAt (𝕜 := ℝ)
          (fun y : ComplexSpace (n + k) => complexOrdinaryPart y)
          ((ordinaryPartCLM n k).restrictScalars ℝ) x := by
        simpa only [fderiv_complexOrdinaryPart] using hp.hasFDerivAt
      have hJ : HasFDerivAt (𝕜 := ℝ) (jetFactor H rest)
          ((fderiv ℂ (jetFactor H rest) (complexOrdinaryPart x)).restrictScalars ℝ)
          (complexOrdinaryPart x) :=
        hJc.hasFDerivAt.restrictScalars ℝ
      exact (HasFDerivAt.comp x hJ hP).fderiv
    rw [hchain, ContinuousLinearMap.comp_apply]
    by_cases hlt : i.val < n
    · have hcast : i = Fin.castAdd k ⟨i.val, hlt⟩ := by ext; simp
      have hPv : (ordinaryPartCLM n k).restrictScalars ℝ
          (Pi.single i (if b then Complex.I else 1)) =
          Pi.single ⟨i.val, hlt⟩ (if b then Complex.I else 1) := by
        have h := ordinaryPartCLM_single_castAdd (n := n) (k := k) ⟨i.val, hlt⟩
          (if b then Complex.I else 1)
        rw [← hcast] at h
        exact h
      rw [hPv, jetFactor_eq_pos (H := H) (b := b) hlt]
      rfl
    · have hfree : i = Fin.natAdd n ⟨i.val - n, by omega⟩ := by
        have hge : n ≤ i.val := by omega
        ext
        simp [Fin.natAdd]
        omega
      have hPv : (ordinaryPartCLM n k).restrictScalars ℝ
          (Pi.single i (if b then Complex.I else 1)) = 0 := by
        have h := ordinaryPartCLM_single_natAdd (n := n) (k := k)
          ⟨i.val - n, by omega⟩ (if b then Complex.I else 1)
        rw [← hfree] at h
        exact h
      rw [hPv, jetFactor_eq_neg (H := H) (b := b) hlt]
      simp


private lemma jetFactor_independent {H : ComplexSpace n → ℂ}
    {w : List (ComplexDerivativeSlot (n + k))} {j : Fin n}
    (y : ComplexSpace n) :
    jetFactor H ((Fin.castAdd k j, true) :: w) y =
      Complex.I * jetFactor H ((Fin.castAdd k j, false) :: w) y := by
  rw [jetFactor_eq_castAdd (H := H) (j := j) (b := true) (rest := w) (x := y),
    jetFactor_eq_castAdd (H := H) (j := j) (b := false) (rest := w) (x := y)]
  simp only [if_true, if_false]
  have hI : (Pi.single j (Complex.I) : ComplexSpace n) = Complex.I • Pi.single j (1 : ℂ) := by
    rw [← Pi.single_smul]; simp
  rw [hI]
  have key : ∀ v : ComplexSpace n,
      fderiv ℂ (jetFactor H w) y (Complex.I • v) =
        Complex.I * fderiv ℂ (jetFactor H w) y v := by
    intro v
    rw [ContinuousLinearMap.map_smul]
    simp [smul_eq_mul]
  exact key (Pi.single j (1 : ℂ))

private lemma jetFactor_free {H : ComplexSpace n → ℂ}
    {w : List (ComplexDerivativeSlot (n + k))} {i : Fin k} (b : Bool) (y : ComplexSpace n) :
    jetFactor H ((Fin.natAdd n i, b) :: w) y = 0 := by
  rw [jetFactor_eq_neg (H := H) (b := b) (by simp [Fin.natAdd])]

private lemma complexOrdinaryPart_input {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (z : ℂ) : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext j
  simp [complexOrdinaryPart, PacketTest.input]

/-- A genuinely holomorphic path source has zero real anti-Cauchy--Riemann defect. -/
private lemma pathDefect_zero_of_analytic {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) :
    fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1 = 0 := by
  have realDerivative := h.differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [realDerivative.fderiv]
  change (fderiv ℂ f z) Complex.I - Complex.I * (fderiv ℂ f z) 1 = 0
  apply sub_eq_zero.mpr
  simpa only [smul_eq_mul, mul_one] using (fderiv ℂ f z).map_smul Complex.I (1 : ℂ)

/-- The independent/path defect of a lifted function whose actual value is an analytic
function of the ordinary part only. -/
private lemma liftedDefect_zero_of_analytic_value {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {g : LiftedFunction (FlagLift F) (n + k)} {D : Set ℂ}
    (Ev : LiftedEvaluation g D T.input) {H : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hH : AnalyticOnNhd ℂ H U) (hUopen : IsOpen U) (hDopen : IsOpen D)
    (hval : ∀ r x, g.value r x = H (complexOrdinaryPart x))
    (hord : ∀ z ∈ D, z ∈ T.ordinary.domain ∧ T.ordinary.value z ∈ R.ordinary.larger)
    (hsub : R.ordinary.larger ⊆ U)
    {z : ℂ} (hz : z ∈ D) (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) :
    liftedDefect Ev word direction z = 0 := by
  obtain ⟨W, r, hWopen, hzW, htag, hjet⟩ := Ev.locally_represented z hz
  have hvalr : g.value r = fun x => H (complexOrdinaryPart x) := funext (hval r)
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ W ∩ D := (hWopen.inter hDopen).mem_nhds ⟨hzW, hz⟩
  have hjetfun : ∀ w ∈ W ∩ D, ∀ wd,
      Ev.jet wd w = jetFactor H wd (complexOrdinaryPart (T.input w)) := by
    intro w hw wd
    rw [hjet w hw |>.2 wd, hvalr]
    have hx : complexOrdinaryPart (T.input w) ∈ U := by
      rw [complexOrdinaryPart_input]; exact hsub (hord w hw.2).2
    exact (jetFactor_spec hH hUopen hx wd).trans (by rw [complexOrdinaryPart_input w])
  have hxU : complexOrdinaryPart (T.input z) ∈ U := by
    rw [complexOrdinaryPart_input]; exact hsub (hord z hz).2
  cases direction with
  | independent s =>
    change Ev.jet ((s, true) :: word) z - Complex.I * Ev.jet ((s, false) :: word) z = 0
    rw [hjetfun z ⟨hzW, hz⟩, hjetfun z ⟨hzW, hz⟩]
    by_cases hk : s.val < n
    · rw [show s = Fin.castAdd k ⟨s.val, hk⟩ from by ext; simp,
        jetFactor_independent (H := H) (w := word) (j := ⟨s.val, hk⟩)]
      ring
    · have hge : n ≤ s.val := by omega
      have hc : s = Fin.natAdd n ⟨s.val - n, by omega⟩ := by
        ext; simp [Fin.natAdd]; omega
      rw [hc, jetFactor_free, jetFactor_free]
      simp
  | path =>
    change fderiv ℝ (Ev.jet word) z Complex.I - Complex.I * fderiv ℝ (Ev.jet word) z 1 = 0
    have heq : Ev.jet word =ᶠ[𝓝 z]
        (fun w => jetFactor H word (complexOrdinaryPart (T.input w))) := by
      filter_upwards [hnear] with w hw
      exact hjetfun w hw word
    rw [heq.fderiv_eq]
    have hord_an : AnalyticAt ℂ (fun w => T.ordinary.value w) z :=
      T.ordinary.holomorphic z (hord z hz).1
    have hJ_an : AnalyticAt ℂ (jetFactor H word) (T.ordinary.value z) :=
      (analyticOnNhd_jetFactor hH word) (T.ordinary.value z) (by
        rw [← complexOrdinaryPart_input]; exact hxU)
    have hcomp : AnalyticAt ℂ
        (fun w => jetFactor H word (complexOrdinaryPart (T.input w))) z := by
      have : (fun w => jetFactor H word (complexOrdinaryPart (T.input w))) =
          (fun w => jetFactor H word (T.ordinary.value w)) := by
        funext w; rw [complexOrdinaryPart_input]
      rw [this]
      exact hJ_an.comp hord_an
    exact pathDefect_zero_of_analytic hcomp

/-- A lifted function with identically zero value has zero defect in every direction. -/
private lemma liftedDefect_zero_of_value_zero {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {g : LiftedFunction (FlagLift F) (n + k)} {D : Set ℂ}
    (Ev : LiftedEvaluation g D T.input) (hDopen : IsOpen D)
    (hval : ∀ r x, g.value r x = 0)
    {z : ℂ} (hz : z ∈ D) (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) :
    liftedDefect Ev word direction z = 0 := by
  obtain ⟨W, r, hWopen, hzW, htag, hjet⟩ := Ev.locally_represented z hz
  have hvalr : g.value r = fun _ => (0 : ℂ) := funext (hval r)
  have hzero : ∀ wd, Ev.jet wd z = 0 := by
    intro wd
    rw [hjet z ⟨hzW, hz⟩ |>.2 wd, hvalr]
    exact congrFun (complexIndependentJet_zero' wd) (T.input z)
  cases direction with
  | independent s =>
    change Ev.jet ((s, true) :: word) z - Complex.I * Ev.jet ((s, false) :: word) z = 0
    rw [hzero, hzero]; simp
  | path =>
    change fderiv ℝ (Ev.jet word) z Complex.I - Complex.I * fderiv ℝ (Ev.jet word) z 1 = 0
    have heq : Ev.jet word =ᶠ[𝓝 z] (fun _ => (0 : ℂ)) := by
      filter_upwards [hWopen.inter hDopen |>.mem_nhds ⟨hzW, hz⟩] with w hw
      rw [hjet w hw |>.2 word, hvalr]
      exact congrFun (complexIndependentJet_zero' word) (T.input w)
    rw [heq.fderiv_eq]
    simpa using pathDefect_zero_of_analytic analyticAt_const

/-- The ordinary chart preimage of a test is open. -/
private lemma isOpen_chartPreimage {R : PacketRequest m n k b} {T : PacketTest F n b R} :
    IsOpen (chartPreimage T E.domain) :=
  ContinuousOn.isOpen_inter_preimage T.ordinary.holomorphic.continuousOn
    T.ordinary.domain_open E.domain_open

/-- The value function of a chart background packet. -/
private lemma flagBackgroundRaw_value (l : Fin m) (α : PacketLabel m) (r : FlagLift F)
    (x : ComplexSpace (n + k)) :
    (flagBackgroundRaw E l α).value r x =
      if α.2 = 0 then E.background (complexOrdinaryPart x) l else 0 := rfl

/-- The zero-prefix background packet of the chart core is the chart background. -/
private lemma toCore_background_value (J : FlagRawJet A word array E) (hm : 0 < m)
    (sign : Bool) (j l : Fin m) (r : FlagLift F) (x : ComplexSpace (n + k)) :
    ((J.toCore hm).background sign j l).value r x = E.background (complexOrdinaryPart x) l := by
  show (if ((0 : Space j.val) = 0) then E.background (complexOrdinaryPart x) l else 0) = _
  simp

/-- The value function of a background raw packet at a label. -/
private lemma toCore_backgroundRaw_value (J : FlagRawJet A word array E) (hm : 0 < m)
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (r : FlagLift F)
    (x : ComplexSpace (n + k)) :
    (((J.toCore hm).backgroundAtlas l).raw sign ⟨j.castSucc, α⟩).value r x =
      if α = 0 then E.background (complexOrdinaryPart x) l else 0 :=
  rfl

private lemma toCore_backgroundRaw_value_any (J : FlagRawJet A word array E) (hm : 0 < m)
    (l : Fin m) (sign : Bool) (α : PacketLabel m) (r : FlagLift F)
    (x : ComplexSpace (n + k)) :
    (((J.toCore hm).backgroundAtlas l).raw sign α).value r x =
      if α.2 = 0 then E.background (complexOrdinaryPart x) l else 0 := rfl

/-- The ordinary chart preimage lies in the domain of every chart background raw packet. -/
private lemma chartPreimage_subset_backgroundRawDomain (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {seed E' : PacketEvaluation (J.toCore hm) T} (hE : ChartReevaluation J hm T seed E')
    (l : Fin m) (sign : Bool) (α : PacketLabel m) :
    chartPreimage T E.domain ⊆ E'.backgroundRawDomain l sign α :=
  hE.backgroundRaw_domain l sign α

/-- The zero defect of a lifted function whose jets are, on the open chart preimage, the jets of
an analytic function of the ordinary part only. -/
private lemma liftedDefect_zero_of_jet_formula {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {g : LiftedFunction (FlagLift F) (n + k)} {D : Set ℂ}
    (Ev : LiftedEvaluation g D T.input) (H : ComplexSpace n → ℂ) {U : Set (ComplexSpace n)}
    (hH : AnalyticOnNhd ℂ H U) (hUopen : IsOpen U)
    (hU : ∀ z ∈ chartPreimage T E.domain, T.ordinary.value z ∈ U)
    (hjet : ∀ (wd : List (ComplexDerivativeSlot (n + k))) (z : ℂ),
      z ∈ chartPreimage T E.domain →
        Ev.jet wd z = complexIndependentJet wd (fun x => H (complexOrdinaryPart x)) (T.input z))
    {z : ℂ} (hz : z ∈ chartPreimage T E.domain) (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) :
    liftedDefect Ev word direction z = 0 := by
  have hsub' : ∀ w ∈ chartPreimage T E.domain, complexOrdinaryPart (T.input w) ∈ U := by
    intro w hw
    rw [complexOrdinaryPart_input]
    exact hU w hw
  have hlin : (fun w => complexIndependentJet word (fun x => H (complexOrdinaryPart x)) (T.input w))
      =ᶠ[𝓝 z] (fun w => jetFactor H word (T.ordinary.value w)) := by
    filter_upwards [isOpen_chartPreimage (E := E) (T := T) |>.mem_nhds hz] with w hw
    rw [jetFactor_spec hH hUopen (hsub' w hw), complexOrdinaryPart_input]
  cases direction with
  | independent s =>
    change Ev.jet ((s, true) :: word) z - Complex.I * Ev.jet ((s, false) :: word) z = 0
    rw [hjet _ z hz, hjet _ z hz, jetFactor_spec hH hUopen (hsub' z hz),
      jetFactor_spec hH hUopen (hsub' z hz)]
    by_cases hs : s.val < n
    · rw [show s = Fin.castAdd k ⟨s.val, hs⟩ from by ext; simp,
        jetFactor_independent (H := H) (w := word) (j := ⟨s.val, hs⟩)]
      ring
    · have hc : s = Fin.natAdd n ⟨s.val - n, by omega⟩ := by
        ext; simp [Fin.natAdd]; omega
      rw [hc, jetFactor_free, jetFactor_free]
      simp
  | path =>
    change fderiv ℝ (Ev.jet word) z Complex.I - Complex.I * fderiv ℝ (Ev.jet word) z 1 = 0
    have hnear : Ev.jet word =ᶠ[𝓝 z]
        (fun w => complexIndependentJet word (fun x => H (complexOrdinaryPart x)) (T.input w)) := by
      filter_upwards [isOpen_chartPreimage (E := E) (T := T) |>.mem_nhds hz] with w hw
      exact hjet word w hw
    rw [hnear.fderiv_eq, hlin.fderiv_eq]
    have hord : AnalyticAt ℂ (fun w => T.ordinary.value w) z :=
      T.ordinary.holomorphic z hz.1
    have hJan : AnalyticAt ℂ (jetFactor H word) (T.ordinary.value z) := by
      have h := analyticOnNhd_jetFactor hH word (complexOrdinaryPart (T.input z)) (hsub' z hz)
      rwa [complexOrdinaryPart_input] at h
    exact pathDefect_zero_of_analytic (hJan.comp hord)

/-- The chart background packets have vanishing source defect in every direction. -/
private lemma background_liftedDefect_zero (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {seed E' : PacketEvaluation (J.toCore hm) T} (hE : ChartReevaluation J hm T seed E')
    (hroom : R.ordinary.larger ⊆ E.domain) (sign : Bool) (j l : Fin m) {z : ℂ}
    (hz : z ∈ chartPreimage T E.domain) (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) :
    liftedDefect (E'.background sign j l) word direction z = 0 :=
  liftedDefect_zero_of_jet_formula (Ev := E'.background sign j l) (H := fun y => E.background y l)
    (E.background_analytic l) E.domain_open (fun _ hw => hw.2)
    (fun wd w hw => hE.background_jet sign j l wd w hw)
    hz word direction

/-- The zero-prefix background raw packets have vanishing source defect in every direction. -/
private lemma backgroundRaw_liftedDefect_zero_zero (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {seed E' : PacketEvaluation (J.toCore hm) T} (hE : ChartReevaluation J hm T seed E')
    (hroom : R.ordinary.larger ⊆ E.domain) (l : Fin m) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ chartPreimage T E.domain) (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) :
    liftedDefect (E'.backgroundRaw l sign ⟨j.castSucc, 0⟩) word direction z = 0 :=
  liftedDefect_zero_of_jet_formula (Ev := E'.backgroundRaw l sign ⟨j.castSucc, 0⟩)
    (H := fun y => E.background y l) (E.background_analytic l) E.domain_open (fun _ hw => hw.2)
    (fun wd w hw => by
      rw [hE.backgroundRaw_jet l sign ⟨j.castSucc, (0 : Space j.val)⟩ wd w hw]
      congr 1
      funext x
      rw [flagBackgroundRaw_value]
      simp)
    hz word direction

/-- Background raw packets at nonzero prefixes are identically zero, so their source defect
vanishes in every direction. -/
private lemma backgroundRaw_liftedDefect_zero_ne (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {seed E' : PacketEvaluation (J.toCore hm) T} (hE : ChartReevaluation J hm T seed E')
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (hα : α ≠ 0) {z : ℂ}
    (hz : z ∈ chartPreimage T E.domain) (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) :
    liftedDefect (E'.backgroundRaw l sign ⟨j.castSucc, α⟩) word direction z = 0 :=
  liftedDefect_zero_of_jet_formula (Ev := E'.backgroundRaw l sign ⟨j.castSucc, α⟩)
    (H := fun _ => (0 : ℂ)) (U := Set.univ) analyticOnNhd_const isOpen_univ
    (fun _ _ => Set.mem_univ _)
    (fun wd w hw => by
      rw [hE.backgroundRaw_jet l sign ⟨j.castSucc, α⟩ wd w hw]
      congr 1
      funext x
      rw [flagBackgroundRaw_value, if_neg hα])
    hz word direction


/-- Logarithmic growth is bounded by the logarithm of a uniform norm bound. -/
private lemma logPlusNorm_le_log_max {z : ℂ} {C : ℝ} (h : ‖z‖ ≤ C) :
    logPlusNorm z ≤ max 0 (Real.log (max 1 C)) := by
  have h1 : max 1 ‖z‖ ≤ max 1 C :=
    max_le (le_max_left _ _) (h.trans (le_max_right _ _))
  have hpos : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc logPlusNorm z = Real.log (max 1 ‖z‖) := rfl
    _ ≤ Real.log (max 1 C) := Real.log_le_log hpos h1
    _ ≤ max 0 (Real.log (max 1 C)) := le_max_right _ _

/-- The jets of the re-evaluated chart backgrounds are uniformly bounded on the rooms. -/
private lemma background_jet_norm_le (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {seed E' : PacketEvaluation (J.toCore hm) T} (hE : ChartReevaluation J hm T seed E')
    (hroom : R.ordinary.larger ⊆ E.domain) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    {sign : Bool} {j l : Fin m} {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ R.derivatives) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    ‖(E'.background sign j l).jet word z‖ ≤ M := by
  have hzpre : z ∈ chartPreimage T E.domain :=
    ⟨(T.room_ordinary_range hz).1, hroom (T.room_ordinary_range hz).2⟩
  rw [hE.background_jet sign j l word z hzpre]
  refine hM l word hw (T.input z) ?_
  rw [complexOrdinaryPart_input]
  exact (T.room_ordinary_range hz).2

/-- The jets of the re-evaluated chart background raw packets are uniformly bounded on the
rooms. -/
private lemma backgroundRaw_jet_norm_le (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {seed E' : PacketEvaluation (J.toCore hm) T} (hE : ChartReevaluation J hm T seed E')
    (hroom : R.ordinary.larger ⊆ E.domain) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    {sign : Bool} {j : Fin m} (α : Space j.val) (l : Fin m)
    {word : List (ComplexDerivativeSlot (n + k))} (hw : word ∈ R.derivatives)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    ‖(E'.backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z‖ ≤ M := by
  have hzpre : z ∈ chartPreimage T E.domain :=
    ⟨(T.room_ordinary_range hz).1, hroom (T.room_ordinary_range hz).2⟩
  rw [hE.backgroundRaw_jet l sign ⟨j.castSucc, α⟩ word z hzpre]
  by_cases hα : α = 0
  · subst hα
    rw [show ((flagBackgroundRaw E l ⟨j.castSucc, (0 : Space j.val)⟩).value none)
        = fun x => E.background (complexOrdinaryPart x) l from by
      funext x
      rw [flagBackgroundRaw_value]
      simp]
    refine hM l word hw (T.input z) ?_
    rw [complexOrdinaryPart_input]
    exact (T.room_ordinary_range hz).2
  · rw [show ((flagBackgroundRaw E l ⟨j.castSucc, α⟩).value none) = fun _ => (0 : ℂ) from by
      funext x
      rw [flagBackgroundRaw_value, if_neg hα]]
    rw [complexIndependentJet_zero']
    simpa using hM0

private lemma backgroundRaw_jet_norm_le_any (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {seed E' : PacketEvaluation (J.toCore hm) T} (hE : ChartReevaluation J hm T seed E')
    (hroom : R.ordinary.larger ⊆ E.domain) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    {roomSign : Bool} {roomBand : Fin m} (sign : Bool) (label : PacketLabel m) (l : Fin m)
    {wd : List (ComplexDerivativeSlot (n + k))} (hwd : wd ∈ R.derivatives)
    {z : ℂ} (hz : z ∈ (T.geometry.room roomSign roomBand).domain) :
    ‖(E'.backgroundRaw l sign label).jet wd z‖ ≤ M := by
  have hzpre : z ∈ chartPreimage T E.domain :=
    ⟨(T.room_ordinary_range hz).1,
      hroom (T.room_ordinary_range hz).2⟩
  rw [hE.backgroundRaw_jet l sign label wd z hzpre]
  by_cases hzero : label.2 = 0
  · have hval : (flagBackgroundRaw E l label).value none =
        fun x => E.background (complexOrdinaryPart x) l := by
      funext x
      rw [flagBackgroundRaw_value, hzero]
      simp
    rw [hval]
    refine hM l wd hwd (T.input z) ?_
    rw [complexOrdinaryPart_input]
    exact (T.room_ordinary_range hz).2
  · have hval : (flagBackgroundRaw E l label).value none = fun _ => (0 : ℂ) := by
      funext x
      rw [flagBackgroundRaw_value, if_neg hzero]
    rw [hval, complexIndependentJet_zero']
    simpa using hM0

/-- A main demand lies in a room of the test. -/
private lemma room_of_mainDemand {S R : PacketRequest m n k b} {T : PacketTest F n b R}
    {sign : Bool} {α : PacketLabel m} {z : ℂ} (h : T.MainDemandAt S sign α z) :
    ∃ s j, z ∈ (T.geometry.room s j).domain := by
  rcases h with ⟨j, p, _, _, hz⟩ | ⟨v, _, _, _, _, _, hz⟩
  · exact ⟨_, _, T.ownerRegion_subset_domain _ _ _ hz⟩
  · exact ⟨_, _, T.ownerRegion_subset_domain _ _ _ hz⟩

/-- An evaluation covers the demands at the points of its own window.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–109. -/
private lemma coverAt_of_window {Tag : Type} {Q : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} (Ev : PacketEvaluation Q T) {z : ℂ}
    (hwin : T.InWindow Ev.coverageThreshold z.re) :
    T.CoverAt Ev.domain Ev.backgroundRawDomain z := by
  refine ⟨?_, ?_⟩
  · intro sign α hdem
    rcases hdem with ⟨j, p, rfl, hl, hz⟩ | ⟨v, hv, hb, rfl, rfl, ho, hz⟩
    · exact Ev.requested_band sign j p hl ⟨hz, hwin⟩
    · have h := Ev.requested_domains v hv ho
      simp only [hb] at h
      exact h ⟨hz, hwin⟩
  · intro v hv l hb ho hz
    have h := Ev.requested_domains v hv ho
    simp only [hb] at h
    exact h ⟨hz, hwin⟩

/-- A raw label requested on the selected window is read on the seed
domain. Re-evaluating the chart changes no main raw domain.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–158. -/
private lemma seedRawDomain (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {seed E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i)}
    (hE : ∀ i, ChartReevaluation J hm (T.test i) (seed i) (E' i))
    (B : RawPacketBounds T E')
    (ready : ∀ i z, (T.test i).InWindow B.threshold z.re →
      (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z)
    (i : ι) (s : Bool) (α : PacketLabel m) (z : ℂ)
    (time : (T.test i).InWindow B.threshold z.re)
    (use : (T.test i).MainDemandAt R s α z) : z ∈ (E' i).domain s α := by
  rw [(hE i).domain]
  exact (ready i z time).1 s α use

/-- A raw-safe column is a safe column at the raised constant when the background jets have
logarithmic size at most the raised amount. -/
private lemma safeColumn_of_rawSafe (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {ι : Type} {TT : ControlledPacketTests F b R ι}
    {E' : ∀ i, PacketEvaluation (J.toCore hm) (TT.test i)}
    (B : RawPacketBounds TT E') (i : ι) {u L : ℝ} (hL : 0 ≤ L)
    (hraw : RawSafeColumn (E' i) B.threshold B.constant u)
    (covered : ∀ s α (z : ℂ), (TT.test i).InWindow B.threshold z.re →
      (TT.test i).MainDemandAt R s α z → z ∈ (E' i).domain s α)
    (hscale : ∀ sign j z, z ∈ ((TT.test i).geometry.room sign j).belowSide →
      B.threshold.Ready (TT.test i).path z.re →
        1 ≤ (((TT.test i).geometry.determination sign j).scale j z).re)
    (hscaleEnt : ∀ sign j (h : 0 < j.val) z,
      z ∈ ((TT.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar →
      z ∈ ((TT.test i).geometry.room sign j).domain →
      B.threshold.Ready (TT.test i).path z.re →
        1 ≤ (((TT.test i).geometry.determination sign j).scale j z).re)
    (hbg : ∀ sign (j : Fin m) (α : Space j.val) l, RequestedBackgroundLabel R sign j α l →
      ∀ word ∈ R.derivatives, ∀ z, z ∈ ((TT.test i).geometry.room sign j).belowSide →
        z.re = u → B.threshold.Ready (TT.test i).path z.re →
          logPlusNorm (((E' i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤ L)
    (hbgEnt : ∀ sign (j : Fin m) (h : 0 < j.val) (α : Space j.val) l,
      RequestedBackgroundLabel R sign j α l →
      (TT.test i).path.scale j u / Real.rpow ((TT.test i).path.referenceLog j u)
        ((TT.test i).geometry.sidePower + 3) < (TT.test i).path.enteringExceptional j →
      ∀ word ∈ R.derivatives, ∀ z,
        z ∈ ((TT.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar →
        z ∈ ((TT.test i).geometry.room sign j).domain → B.threshold.Ready (TT.test i).path z.re →
        |(TT.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
          (TT.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
            R.collarWindowConstant * Real.log (2 + (TT.test i).path.enteringExceptional j) →
        logPlusNorm (((E' i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤ L) :
    SafeColumn (E' i) B.threshold (B.constant + L) u where
  growth := by
    intro sign j α word hw z hz hzu hwr hdem
    have hZ := hscale sign j z hz hwr.2
    have hZpos : (0 : ℝ) < (((TT.test i).geometry.determination sign j).scale j z).re :=
      lt_of_lt_of_le one_pos hZ
    exact (hraw.growth sign j α (hdem.requestedMainLabel) word hw z hz (covered _ _ z hwr hdem) hzu hwr.2).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) hZpos.le)
  entering := by
    intro sign j hj α hEnter word hw z hcol hdom hwr hdem hwin
    have hZ := hscaleEnt sign j hj z hcol hdom hwr.2
    have hZpos : (0 : ℝ) < (((TT.test i).geometry.determination sign j).scale j z).re :=
      lt_of_lt_of_le one_pos hZ
    exact (hraw.entering sign j hj α (hdem.requestedMainLabel) hEnter word hw z hcol hdom
      (covered _ _ z hwr hdem) hwr.2 hwin).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) hZpos.le)
  background_growth := by
    intro sign j α l hlab word hw z hz hzu hwr _hdem
    have hZ := hscale sign j z hz hwr.2
    refine (hbg sign j α l hlab word hw z hz hzu hwr.2).trans ?_
    calc L ≤ L * (((TT.test i).geometry.determination sign j).scale j z).re :=
          le_mul_of_one_le_right hL hZ
      _ ≤ (B.constant + L) * (((TT.test i).geometry.determination sign j).scale j z).re :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left B.constant_positive.le)
            (le_of_lt (lt_of_lt_of_le one_pos hZ))
  background_entering := by
    intro sign j hj α l hlab hEnter word hw z hcol hdom hwr _hdem hwin
    have hZ := hscaleEnt sign j hj z hcol hdom hwr.2
    refine (hbgEnt sign j hj α l hlab hEnter word hw z hcol hdom hwr.2 hwin).trans ?_
    calc L ≤ L * (((TT.test i).geometry.determination sign j).scale j z).re :=
          le_mul_of_one_le_right hL hZ
      _ ≤ (B.constant + L) * (((TT.test i).geometry.determination sign j).scale j z).re :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left B.constant_positive.le)
            (le_of_lt (lt_of_lt_of_le one_pos hZ))


/-- The entry costs of the exceptional entering collars are nonnegative. -/
private lemma exceptional_nonneg {P : FreePath F} (i : Fin m) : 0 ≤ P.exceptional i := by
  cases h : P.uncappedAnchor i with
  | none => simp only [FreePath.exceptional, h]; norm_num
  | some x =>
    simp only [FreePath.exceptional, h]
    change 0 ≤ Real.log (2 + x)
    apply Real.log_nonneg
    have hx := P.uncapped_positive i x h
    linarith

private lemma enteringExceptional_nonneg {P : FreePath F} (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · exact exceptional_nonneg _
  · exact le_rfl

/-- The retained angular buffer has positive real scale. -/
private lemma angular_scale_re_positive {P : FreePath F} (G : AngularGeometry P) {sign : Bool}
    {j i : Fin m} {z : ℂ} (hji : j ≤ i) (hz : z ∈ (G.room sign j).domain) :
    0 < ((G.determination sign j).scale i z).re := by
  have href := G.reference_positive sign j i z.re hz.1
  have hpositive : 0 < P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact hpositive.trans_le (G.retained_buffer sign j i z hji hz)

/-- The logarithmic size of a uniformly bounded background jet. -/
private noncomputable def backgroundLogBound (M : ℝ) : ℝ := max 1 (Real.log (max 1 M))

private lemma backgroundLogBound_nonneg (M : ℝ) : 0 ≤ backgroundLogBound M :=
  le_trans zero_le_one (le_max_left _ _)

private lemma one_le_backgroundLogBound (M : ℝ) : 1 ≤ backgroundLogBound M :=
  le_max_left _ _

private lemma logPlusNorm_le_backgroundLogBound {z : ℂ} {M : ℝ} (h : ‖z‖ ≤ M) :
    logPlusNorm z ≤ backgroundLogBound M := by
  have h1 : max 1 ‖z‖ ≤ max 1 M :=
    max_le (le_max_left _ _) (h.trans (le_max_right _ _))
  have hpos : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc logPlusNorm z = Real.log (max 1 ‖z‖) := rfl
    _ ≤ Real.log (max 1 M) := Real.log_le_log hpos h1
    _ ≤ backgroundLogBound M := le_max_right _ _


/-- A source defect proved zero has the empty source decomposition. -/
private def sourceDecompositionOfZero' {Tag : Type} {C' : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} (Ev : PacketEvaluation C' T)
    (sign : Bool) (j : Fin m) (a : PacketAtom C')
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k))
    (H : RateThreshold m) (domain : (T.geometry.room sign j).domain ⊆ a.domain Ev)
    (zero : ∀ z ∈ (T.geometry.room sign j).domain,
      liftedDefect (a.evaluation Ev) word direction z = 0) :
    SourceDecomposition Ev sign j a word direction H where
  count := 0
  source := Fin.elim0
  atom_domain := fun z hz => domain (T.admittedRegion_subset_domain _ _ _ _ hz.1)
  exact_sum := by
    intro z hz
    simpa using zero z (T.admittedRegion_subset_domain _ _ _ _ hz.1)
  root_count := fun _ => rfl

/-- A transition at a larger constant. -/
private def strengthenTransition {R : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b R ι} {Tag : Type} {C' : PacketCore Tag F n b}
    {Ev : ∀ i, PacketEvaluation C' (T.test i)} {t : TransitionRequest m}
    {H : RateThreshold m} {K K' : ℝ} (hKK : K ≤ K')
    (U : UniformTransition T Ev t H K) : UniformTransition T Ev t H K' where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation := U.evaluation
  estimate := fun i word hw z hz =>
    (U.estimate i word hw z hz).trans (mul_le_mul_of_nonneg_right hKK (Real.exp_pos _).le)

/-- The rooms lie in the ordinary chart preimage. -/
private lemma room_subset_chartPreimage {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (hroom : R.ordinary.larger ⊆ E.domain) (sign : Bool) (j : Fin m) :
    (T.geometry.room sign j).domain ⊆ chartPreimage T E.domain :=
  fun z hz => ⟨(T.room_ordinary_range hz).1,
    hroom (T.room_ordinary_range hz).2⟩


/-- The source properties a packet bound needs from every supplied source decomposition. -/
private structure GoodSource {Tag : Type} {C' : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {Ev : PacketEvaluation C' T}
    {sign : Bool} {j : Fin m} {a : PacketAtom C'}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H : RateThreshold m} {K : ℝ} (nCount : ℕ) (prec : ℝ)
    (S : SourceDecomposition Ev sign j a word direction H) : Prop where
  count_le : S.count ≤ nCount
  precision : ∀ q, prec ≤ (S.source q).precision
  prefactor : ∀ q, (S.source q).prefactor ≤ K
  cost_lower : ∀ q, prec ≤ (S.source q).costLower

/-- Source decompositions for every requested source object: the primitive's own raw sources and
the empty decompositions of the holomorphic chart backgrounds. -/
private noncomputable def uniformSourcePkg (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (seed E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i))
    (hE : ∀ i, ChartReevaluation J hm (T.test i) (seed i) (E' i))
    (hroom : R.ordinary.larger ⊆ E.domain)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    (B : RawPacketBounds T E')
    (i : ι) (sign : Bool) (j : Fin m)
    (a : PacketAtom (J.toCore hm)) (ha : RequestedSourceObject R sign j a)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (direction : DefectDirection (n + k)) :
    {S : SourceDecomposition (E' i) sign j a word direction B.threshold //
      GoodSource B.sourceCount B.sourcePrecision (K := B.constant + backgroundLogBound M) S} :=
  Classical.choice (by
    rcases ha with ⟨α, rfl, hreq⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, hlab⟩
    · have hlab := hreq
      exact ⟨B.sources i sign j α hlab word hw direction,
        ⟨B.source_count i sign j α hlab word hw direction,
         B.source_precision i sign j α hlab word hw direction,
         fun q => (B.source_prefactor i sign j α hlab word hw direction q).trans
           (le_add_of_nonneg_right (backgroundLogBound_nonneg M)),
         B.source_cost_lower i sign j α hlab word hw direction⟩⟩
    · exact ⟨sourceDecompositionOfZero' (E' i) sign j (.background sign j l) word direction
        B.threshold (fun _ hz => hz)
        (fun z hz => background_liftedDefect_zero J hm (hE i) hroom sign j l
          (room_subset_chartPreimage (E := E) hroom sign j hz) word direction),
        ⟨Nat.zero_le _, fun q => Fin.elim0 q, fun q => Fin.elim0 q, fun q => Fin.elim0 q⟩⟩
    · by_cases hα : α = 0
      · subst hα
        exact ⟨sourceDecompositionOfZero' (E' i) sign j (.backgroundRaw l sign ⟨j.castSucc, 0⟩)
          word direction B.threshold
          (fun z hz => (hE i).backgroundRaw_domain l sign _
            (room_subset_chartPreimage (E := E) hroom sign j hz))
          (fun z hz => backgroundRaw_liftedDefect_zero_zero J hm (hE i) hroom l sign j
            (room_subset_chartPreimage (E := E) hroom sign j hz) word direction),
          ⟨Nat.zero_le _, fun q => Fin.elim0 q, fun q => Fin.elim0 q, fun q => Fin.elim0 q⟩⟩
      · exact ⟨sourceDecompositionOfZero' (E' i) sign j (.backgroundRaw l sign ⟨j.castSucc, α⟩)
          word direction B.threshold
          (fun z hz => (hE i).backgroundRaw_domain l sign _
            (room_subset_chartPreimage (E := E) hroom sign j hz))
          (fun z hz => backgroundRaw_liftedDefect_zero_ne J hm (hE i) l sign j α hα
            (room_subset_chartPreimage (E := E) hroom sign j hz) word direction),
          ⟨Nat.zero_le _, fun q => Fin.elim0 q, fun q => Fin.elim0 q, fun q => Fin.elim0 q⟩⟩)

/-- Raw-label bounds of a chart re-evaluation give the full undifferentiated packet bounds, with
the raw fields kept and the chart background packets bounded through their jets. -/
private noncomputable def uniformBoundsOfRawBounds (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (seed E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i))
    (hE : ∀ i, ChartReevaluation J hm (T.test i) (seed i) (E' i))
    (hroom : R.ordinary.larger ⊆ E.domain)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    (B : RawPacketBounds T E')
    (hcov : ∀ i z, (T.test i).InWindow B.threshold z.re →
      (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z) :
    UniformPacketBounds T E' where
  constant := B.constant + backgroundLogBound M
  constant_positive := add_pos_of_pos_of_nonneg B.constant_positive (backgroundLogBound_nonneg M)
  threshold := B.threshold
  threshold_expressions := B.threshold_expressions
  coverage := by
    intro i z hwin
    refine ⟨fun sign α hdem => ?_, fun v _ l _ _ hz => ?_⟩
    · rw [(hE i).domain]
      exact (hcov i z hwin).1 sign α hdem
    · exact (hE i).backgroundRaw_domain l v.sign v.label
        (room_subset_chartPreimage (E := E) hroom _ _ ((T.test i).ownerRegion_subset_domain _ _ _ hz))
  comparisons_diverge := B.comparisons_diverge
  raw_growth := by
    intro i sign j α word hw z hzm
    have hα := hzm.2.requestedMainLabel
    have hz : z ∈ ((T.test i).geometry.room sign j).belowSide := hzm.1.1
    have hr : B.threshold.Ready (T.test i).path z.re := hzm.1.2.2
    have hZ := B.scale_large i sign j z hz hr
    have hent := enteringExceptional_nonneg (P := (T.test i).path) j
    have hK := B.constant_positive.le
    have hL := backgroundLogBound_nonneg M
    have h1 := B.raw_growth i sign j α hα word hw z hz (seedRawDomain J hm hE B hcov i _ _ z hzm.1.2 hzm.2) hr
    have h2 : B.constant * (((T.test i).geometry.determination sign j).scale j z).re +
        B.constant * (T.test i).path.enteringExceptional j ≤
        (B.constant + backgroundLogBound M) *
            (((T.test i).geometry.determination sign j).scale j z).re +
          (B.constant + backgroundLogBound M) * (T.test i).path.enteringExceptional j := by
      have hle : B.constant ≤ B.constant + backgroundLogBound M := le_add_of_nonneg_right hL
      nlinarith [hZ, hent, mul_le_mul_of_nonneg_right hle (le_of_lt (lt_of_lt_of_le one_pos hZ)),
        mul_le_mul_of_nonneg_right hle hent]
    exact h1.trans h2
  side_growth := by
    intro i sign j α word hw z hzm hdem
    have hα := hdem.requestedMainLabel
    have hz : z ∈ ((T.test i).geometry.room sign j).fringe := hzm.1
    have hr : B.threshold.Ready (T.test i).path z.re := hzm.2.2
    have hZ := B.scale_large i sign j z (BandRoom.fringe_subset_belowSide _ hz) hr
    have h1 := B.side_growth i sign j α hα word hw z hz (seedRawDomain J hm hE B hcov i _ _ z hzm.2 hdem) hr
    have hle : B.constant ≤ B.constant + backgroundLogBound M :=
      le_add_of_nonneg_right (backgroundLogBound_nonneg M)
    exact h1.trans (mul_le_mul_of_nonneg_right hle (le_of_lt (lt_of_lt_of_le one_pos hZ)))
  background_raw_growth := by
    intro i sign j α l hlab word hw z hz hwin _hdem
    have hr : B.threshold.Ready (T.test i).path z.re := hwin.2
    have hZ := B.scale_large i sign j z hz hr
    have hent := enteringExceptional_nonneg (P := (T.test i).path) j
    have hlog := logPlusNorm_le_backgroundLogBound
      (backgroundRaw_jet_norm_le J hm (hE i) hroom hM0 hM α l hw
        (BandRoom.belowSide_subset_domain _ hz))
    refine hlog.trans ?_
    have hL := backgroundLogBound_nonneg M
    have hK := B.constant_positive.le
    have h1 : backgroundLogBound M ≤ backgroundLogBound M *
        (((T.test i).geometry.determination sign j).scale j z).re :=
      le_mul_of_one_le_right hL hZ
    have h2 : backgroundLogBound M *
        (((T.test i).geometry.determination sign j).scale j z).re ≤
        (B.constant + backgroundLogBound M) *
            (((T.test i).geometry.determination sign j).scale j z).re +
          (B.constant + backgroundLogBound M) * (T.test i).path.enteringExceptional j := by
      have hstep : backgroundLogBound M *
          (((T.test i).geometry.determination sign j).scale j z).re ≤
          (B.constant + backgroundLogBound M) *
            (((T.test i).geometry.determination sign j).scale j z).re :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK)
          (le_of_lt (lt_of_lt_of_le one_pos hZ))
      have hadd : (0:ℝ) ≤ (B.constant + backgroundLogBound M) *
          (T.test i).path.enteringExceptional j :=
        mul_nonneg (by linarith) hent
      linarith
    exact h1.trans h2
  background_raw_side := by
    intro i sign j α l hlab word hw z hz hwin _hdem
    have hr : B.threshold.Ready (T.test i).path z.re := hwin.2
    have hbelow := BandRoom.fringe_subset_belowSide ((T.test i).geometry.room sign j) hz
    have hZ := B.scale_large i sign j z hbelow hr
    have hlog := logPlusNorm_le_backgroundLogBound
      (backgroundRaw_jet_norm_le J hm (hE i) hroom hM0 hM α l hw
        (BandRoom.belowSide_subset_domain _ hbelow))
    refine hlog.trans ?_
    exact (le_mul_of_one_le_right (backgroundLogBound_nonneg M) hZ).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left B.constant_positive.le)
        (le_of_lt (lt_of_lt_of_le one_pos hZ)))
  background_jets := by
    refine ⟨M, fun i sign j l word hw z hz hr => ?_⟩
    exact background_jet_norm_le J hm (hE i) hroom hM0 hM hw
      (BandRoom.belowSide_subset_domain _ hz)
  safe_columns := by
    intro i a ha hready
    obtain ⟨u, hu, hraw⟩ := B.raw_safe i a ha hready
    refine ⟨u, hu, ?_⟩
    refine safeColumn_of_rawSafe J hm B i (backgroundLogBound_nonneg M) hraw (seedRawDomain J hm hE B hcov i)
      (fun sign j z hz hr => B.scale_large i sign j z hz hr)
      (fun sign j hj z hc hd hr => B.scale_large_entering i sign j hj z hc hd hr) ?_ ?_
    · intro sign j α l hlab word hw z hz hzu hr
      exact logPlusNorm_le_backgroundLogBound
        (backgroundRaw_jet_norm_le J hm (hE i) hroom hM0 hM α l hw
          (BandRoom.belowSide_subset_domain _ hz))
    · intro sign j hj α l hlab hEnter word hw z hc hd hr hwin
      exact logPlusNorm_le_backgroundLogBound
        (backgroundRaw_jet_norm_le J hm (hE i) hroom hM0 hM α l hw hd)
  transition := fun t ht => strengthenTransition (le_add_of_nonneg_right (backgroundLogBound_nonneg M))
    (B.transition t ht)
  joinPrecision := 1
  joinPrecision_positive := one_pos
  fringePrecision := 1
  fringePrecision_positive := one_pos
  background_join := by
    intro i sign j h l z hz hr
    have hzpre := room_subset_chartPreimage (E := E) hroom sign j hz.1
    rw [hE i |>.background_jet sign j l [] z hzpre,
      hE i |>.background_jet sign ⟨j.val + 1, h⟩ l [] z hzpre, sub_self, norm_zero]
    exact mul_nonneg (add_pos_of_pos_of_nonneg B.constant_positive (backgroundLogBound_nonneg M)).le
      (Real.exp_pos _).le
  background_fringe := by
    intro i sign j h l z hz hr
    have hzpre := room_subset_chartPreimage (E := E) hroom sign j hz.1
    rw [hE i |>.background_jet sign j l [] z hzpre,
      hE i |>.background_jet sign ⟨j.val + 1, h⟩ l [] z hzpre, sub_self, norm_zero]
    exact mul_nonneg (add_pos_of_pos_of_nonneg B.constant_positive (backgroundLogBound_nonneg M)).le
      (Real.exp_pos _).le
  sourceCount := B.sourceCount
  sourcePrecision := B.sourcePrecision
  sourcePrecision_positive := B.sourcePrecision_positive
  sources := fun i sign j a ha word hw direction =>
    (uniformSourcePkg J hm T seed E' hE hroom hM0 hM B i sign j a ha word hw direction).1
  source_count := fun i sign j a ha word hw direction =>
    (uniformSourcePkg J hm T seed E' hE hroom hM0 hM B i sign j a ha word hw direction).2.count_le
  source_precision := fun i sign j a ha word hw direction q =>
    (uniformSourcePkg J hm T seed E' hE hroom hM0 hM B i sign j a ha word hw direction).2.precision q
  source_prefactor := fun i sign j a ha word hw direction q =>
    (uniformSourcePkg J hm T seed E' hE hroom hM0 hM B i sign j a ha word hw direction).2.prefactor q
  source_cost_lower := fun i sign j a ha word hw direction q =>
    (uniformSourcePkg J hm T seed E' hE hroom hM0 hM B i sign j a ha word hw direction).2.cost_lower q
end Helpers

private lemma packetChild_prefix_eq_zero {m : ℕ} (j : Fin m) (α : Space j.val) (a : ℝ) :
    (PacketLabel.child j α a).2 = 0 ↔ α = 0 ∧ a = 0 := by
  change (Fin.snoc α a : Space (j.val + 1)) = 0 ↔ α = 0 ∧ a = 0
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrFun h i.castSucc
      simpa using hi
    · have hi := congrFun h (Fin.last j.val)
      simpa using hi
  · rintro ⟨rfl, rfl⟩
    funext i
    refine Fin.lastCases ?_ ?_ i <;> simp

/-- The chart background tree retains its constant child at every prefix. -/
private def chartBackgroundTruncation (J : FlagRawJet A word array E) (hm : 0 < m)
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ) :
    PrefixTruncation ((J.toCore hm).backgroundAtlas l).tree sign j α M := by
  refine { cutoff := max 0 M + 1, deeper := ?_, terms := {0}, exact_terms := ?_ }
  · have h := le_max_right (0 : ℝ) M
    linarith
  · intro a
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      constructor
      · change (0 : ℝ) ∈ ({0} : Set ℝ)
        simp
      · have h := le_max_left (0 : ℝ) M
        linarith
    · rintro ⟨ha, _⟩
      change a ∈ ({0} : Set ℝ) at ha
      simpa using ha

private noncomputable def localFormulaValue {Tag : Type} {C' : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    [DecidableEq (PacketAtom C')]
    (Ev : PacketEvaluation C' T) (f : PacketFormula C') (z : ℂ)
    (r : ∀ a : f.atoms.toFinset,
      RepresentativeAt a.val.function ((a.val.evaluation Ev).lift) (T.input z)) :
    PacketAtom C' → ComplexSpace (n + k) → ℂ := by
  classical
  exact fun a x => if h : a ∈ f.atoms then
    (a.function.value (r ⟨a, by simpa only [List.mem_toFinset] using h⟩).representative) x
  else 0

private theorem liftedEvaluation_sample_representative {Tag : Type} {d : ℕ}
    {g : LiftedFunction Tag d} {domain : Set ℂ} {input : ℂ → ComplexSpace d}
    (Ev : LiftedEvaluation g domain input) {z : ℂ} (hz : z ∈ domain) :
    ∃ r : RepresentativeAt g Ev.lift (input z),
      ∀ word, Ev.jet word z = complexIndependentJet word (g.value r.representative) (input z) := by
  obtain ⟨W, r, _, hW, htag, hrep⟩ := Ev.locally_represented z hz
  exact ⟨⟨r, (hrep z ⟨hW, hz⟩).1, htag⟩, (hrep z ⟨hW, hz⟩).2⟩

/-- Build an ambient formula evaluation from local representatives chosen at each point. -/
private noncomputable def formulaEvaluationOfLocalRepresentatives
    {Tag : Type} {C' : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} [DecidableEq (PacketAtom C')]
    (Ev : PacketEvaluation C' T) (f : PacketFormula C')
    (D : Set ℂ) (domains : ∀ a ∈ f.atoms, D ⊆ a.domain Ev)
    (regular : ∀ z (hz : z ∈ D)
      (r : ∀ a : f.atoms.toFinset,
        RepresentativeAt a.val.function ((a.val.evaluation Ev).lift) (T.input z)),
      ∀ x, f.RegularAt (localFormulaValue Ev f z r) x)
    (zero : ∀ z (hz : z ∈ D)
      (r : ∀ a : f.atoms.toFinset,
        RepresentativeAt a.val.function ((a.val.evaluation Ev).lift) (T.input z)),
      f.eval (localFormulaValue Ev f z r) = 0) : FormulaEvaluation Ev f D := by
  classical
  refine { atom_domains := domains, jet := fun _ _ => 0, local_formula := ?_ }
  intro z hz
  let entries := f.atoms.toFinset
  let r : ∀ a : entries, RepresentativeAt a.val.function ((a.val.evaluation Ev).lift) (T.input z) :=
    fun a => Classical.choose (liftedEvaluation_sample_representative (a.val.evaluation Ev)
      (domains a.val (by simpa only [entries, List.mem_toFinset] using a.property) hz))
  let W := ⋂ a : entries, a.val.function.domain (r a).representative
  have hW : IsOpen W := isOpen_iInter_of_finite fun a =>
    a.val.function.domain_open (r a).representative
  have hzW : T.input z ∈ W := mem_iInter.mpr fun a => (r a).contains
  let v := localFormulaValue Ev f z r
  refine ⟨W, v, hW, hzW, ?_, ?_, ?_⟩
  · intro a ha
    let a' : entries := ⟨a, by simpa only [entries, List.mem_toFinset] using ha⟩
    refine ⟨(r a').representative, (r a').same_lift, ?_, ?_⟩
    · intro x hx
      exact mem_iInter.mp hx a'
    · intro x hx
      dsimp [v, localFormulaValue]
      rw [dif_pos ha]
  · intro x hx
    exact regular z hz r x
  · intro wd
    change (0 : ℂ) = complexIndependentJet wd (f.eval v) (T.input z)
    rw [zero z hz r, complexIndependentJet_zero_general]
    simp

private structure RawAssemblyNumericalFacts {Tag : Type} {C' : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E' : ∀ i, PacketEvaluation C' (T.test i)}
    (B : RawPacketBounds T E') (i : ι) (sign : Bool) (j : Fin m)
    (a : PacketAtom C') (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (S : SourceDecomposition (E' i) sign j a word direction B.threshold)
    (epsilon K : ℝ) (H : RateThreshold m) : Prop where
  cost_large : ∀ q z, z ∈ ((T.test i).geometry.room sign j).domain →
    H.Ready (T.test i).path z.re → (S.source q).value z ≠ 0 →
      1 ≤ epsilon * (S.source q).cost z
  raw_loss : ∀ q z, z ∈ ((T.test i).geometry.room sign j).domain →
    H.Ready (T.test i).path z.re → (S.source q).value z ≠ 0 →
    ∀ sign' α', R.RequestedMainLabel sign' α' → ∀ word' ∈ R.derivatives,
      z ∈ (E' i).lossDomain sign' α' →
      logPlusNorm (((E' i).raw sign' α').jet word' z) ≤
        epsilon * (S.source q).cost z + K
  rule_loss : ∀ q z, z ∈ ((T.test i).geometry.room sign j).domain →
    H.Ready (T.test i).path z.re → (S.source q).value z ≠ 0 →
    ∀ c r hr hd hl cos hc,
      (S.source q).mechanism = SourceMechanism.cutoff c r hr hd hl cos hc →
      ∀ word' ∈ R.derivatives,
        logPlusNorm (((E' i).cutoff c).jet word' z) ≤
          epsilon * (S.source q).cost z + K
  normalization_loss : ∀ q z, z ∈ ((T.test i).geometry.room sign j).domain →
    H.Ready (T.test i).path z.re → (S.source q).value z ≠ 0 →
    ∀ r (hr : r ∈ R.normalizations), r.band = j → ∀ word' ∈ R.derivatives,
      logPlusNorm ((B.normalization i sign r hr).jet word' z) ≤
        epsilon * (S.source q).cost z + K
  scale_loss : ∀ q z, z ∈ ((T.test i).geometry.room sign j).domain →
    H.Ready (T.test i).path z.re → (S.source q).value z ≠ 0 →
    ∀ sign' (j' l : Fin m), j' ≤ l → z ∈ ((T.test i).geometry.room sign' j').domain →
      |(((T.test i).geometry.determination sign' j').scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination sign' j').scale l z) ≤
        epsilon * (S.source q).cost z + K
  background_raw_loss : ∀ q z, z ∈ ((T.test i).geometry.room sign j).domain →
    H.Ready (T.test i).path z.re → (S.source q).value z ≠ 0 →
    ∀ sign' (j' : Fin m) (α : Space j'.val) l,
      RequestedBackgroundLabel R sign' j' α l →
      ∀ word' ∈ R.derivatives,
        z ∈ (E' i).backgroundRawDomain l sign' ⟨j'.castSucc, α⟩ →
        logPlusNorm (((E' i).backgroundRaw l sign' ⟨j'.castSucc, α⟩).jet word' z) ≤
          epsilon * (S.source q).cost z + K
  background_loss : ∀ q z, z ∈ ((T.test i).geometry.room sign j).domain →
    H.Ready (T.test i).path z.re → (S.source q).value z ≠ 0 →
    ∀ l word', word' ∈ R.derivatives →
      logPlusNorm (((E' i).background sign j l).jet word' z) ≤
        epsilon * (S.source q).cost z + K

private structure RawAssemblySourceFacts {Tag : Type} {C' : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E' : ∀ i, PacketEvaluation C' (T.test i)}
    (B : RawPacketBounds T E') (i : ι) (sign : Bool) (j : Fin m)
    (a : PacketAtom C') (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (S : SourceDecomposition (E' i) sign j a word direction B.threshold)
    (K : ℝ) : Prop where
  good : GoodSource B.sourceCount B.sourcePrecision (K := K) S
  source_cutoff : ∀ q, (S.source q).mechanism.joinIndex = none
  numerical : ∀ epsilon c H, 0 ≤ c →
    NumericalRawSourceLossBounds T E' B.threshold B.sources B.normalization epsilon c H →
    RawAssemblyNumericalFacts B i sign j a word direction S epsilon (c + K) H

/-- The chosen sources keep their cutoff-loss properties as propositions. -/
private noncomputable def rawAssemblySourcePackage
    (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (seed E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i))
    (hE : ∀ i, ChartReevaluation J hm (T.test i) (seed i) (E' i))
    (hroom : R.ordinary.larger ⊆ E.domain) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    (B : RawPacketBounds T E')
    (i : ι) (sign : Bool) (j : Fin m)
    (a : PacketAtom (J.toCore hm)) (ha : RequestedSourceObject R sign j a)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (direction : DefectDirection (n + k)) :
    {S : SourceDecomposition (E' i) sign j a word direction B.threshold //
      RawAssemblySourceFacts B i sign j a word direction S (B.constant + backgroundLogBound M)} :=
  Classical.choice (by
    rcases ha with ⟨α, rfl, hreq⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, hlabel⟩
    · have hα := hreq
      exact ⟨B.sources i sign j α hα word hw direction, {
        good := ⟨B.source_count i sign j α hα word hw direction,
          B.source_precision i sign j α hα word hw direction,
          fun q => (B.source_prefactor i sign j α hα word hw direction q).trans
            (le_add_of_nonneg_right (backgroundLogBound_nonneg M)),
          B.source_cost_lower i sign j α hα word hw direction⟩
        source_cutoff := B.source_cutoff i sign j α hα word hw direction
        numerical := by
          intro epsilon c H hc hn
          have hK : 0 ≤ B.constant + backgroundLogBound M :=
            add_nonneg B.constant_positive.le (backgroundLogBound_nonneg M)
          refine {
            cost_large := hn.cost_large i sign j α hα word hw direction
            raw_loss := ?_
            rule_loss := ?_
            normalization_loss := ?_
            scale_loss := ?_
            background_raw_loss := ?_
            background_loss := ?_ }
          · intro q z hz hr hv sign' α' hα' word' hw' hdom
            exact (hn.raw_loss i sign j α hα word hw direction q z hz hr hv
              sign' α' hα' word' hw' hdom).trans (by linarith)
          · intro q z hz hr hv cutoff r hr' hd hl cos hcut hmech word' hw'
            exact (hn.rule_loss i sign j α hα word hw direction q z hz hr hv
              cutoff r hr' hd hl cos hcut hmech word' hw').trans (by linarith)
          · intro q z hz hr hv r hr' hband word' hw'
            exact (hn.normalization_loss i sign j α hα word hw direction q z hz hr hv
              r hr' hband word' hw').trans (by linarith)
          · intro q z hz hr hv sign' j' l hjl hroom'
            exact (hn.scale_loss i sign j α hα word hw direction q z hz hr hv
              sign' j' l hjl hroom').trans (by linarith)
          · intro q z hz hr hv sign' j' α' l hlab word' hw' hdom
            have hcost := hn.cost_large i sign j α hα word hw direction q z hz hr hv
            have hnorm := backgroundRaw_jet_norm_le_any J hm (hE i) hroom hM0 hM
              (roomSign := sign) (roomBand := j) sign' ⟨j'.castSucc, α'⟩ l hw' hz
            have hlog := logPlusNorm_le_backgroundLogBound hnorm
            have hconstant := B.constant_positive.le
            linarith
          · intro q z hz hr hv l word' hw'
            have hcost := hn.cost_large i sign j α hα word hw direction q z hz hr hv
            have hnorm := background_jet_norm_le (J := J) (hm := hm) (hE := hE i)
              (hroom := hroom) (hM0 := hM0) (hM := hM) (sign := sign) (j := j) (l := l)
              hw' hz
            have hlog := logPlusNorm_le_backgroundLogBound hnorm
            have hconstant := B.constant_positive.le
            linarith }⟩
    · let S := sourceDecompositionOfZero' (E' i) sign j (.background sign j l) word direction
        B.threshold (fun _ hz => hz)
        (fun z hz => background_liftedDefect_zero J hm (hE i) hroom sign j l
          (room_subset_chartPreimage (E := E) hroom sign j hz) word direction)
      exact ⟨S, {
        good := ⟨Nat.zero_le _, fun q => Fin.elim0 q, fun q => Fin.elim0 q, fun q => Fin.elim0 q⟩
        source_cutoff := by intro q; exact Fin.elim0 q
        numerical := by
          intro epsilon c H hc hn
          constructor <;> intro q <;> exact Fin.elim0 q }⟩
    · by_cases hα : α = 0
      · subst hα
        let S := sourceDecompositionOfZero' (E' i) sign j
          (.backgroundRaw l sign ⟨j.castSucc, 0⟩) word direction B.threshold
          (fun z hz => (hE i).backgroundRaw_domain l sign _
            (room_subset_chartPreimage (E := E) hroom sign j hz))
          (fun z hz => backgroundRaw_liftedDefect_zero_zero J hm (hE i) hroom l sign j
            (room_subset_chartPreimage (E := E) hroom sign j hz) word direction)
        exact ⟨S, {
          good := ⟨Nat.zero_le _, fun q => Fin.elim0 q, fun q => Fin.elim0 q, fun q => Fin.elim0 q⟩
          source_cutoff := by intro q; exact Fin.elim0 q
          numerical := by
            intro epsilon c H hc hn
            constructor <;> intro q <;> exact Fin.elim0 q }⟩
      · let S := sourceDecompositionOfZero' (E' i) sign j
          (.backgroundRaw l sign ⟨j.castSucc, α⟩) word direction B.threshold
          (fun z hz => (hE i).backgroundRaw_domain l sign _
            (room_subset_chartPreimage (E := E) hroom sign j hz))
          (fun z hz => backgroundRaw_liftedDefect_zero_ne J hm (hE i) l sign j α hα
            (room_subset_chartPreimage (E := E) hroom sign j hz) word direction)
        exact ⟨S, {
          good := ⟨Nat.zero_le _, fun q => Fin.elim0 q, fun q => Fin.elim0 q, fun q => Fin.elim0 q⟩
          source_cutoff := by intro q; exact Fin.elim0 q
          numerical := by
            intro epsilon c H hc hn
            constructor <;> intro q <;> exact Fin.elim0 q }⟩)

/-- A local formula evaluation of a chart background transition. -/
private noncomputable def chartBackgroundTransitionEvaluation
    (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {seed Ev : PacketEvaluation (J.toCore hm) T}
    (hE : ChartReevaluation J hm T seed Ev) (hroom : R.ordinary.larger ⊆ E.domain)
    (l : Fin m) (sign : Bool) (j : Fin m) (budget : ℝ) :
    FormulaEvaluation Ev
      (PacketFormula.backgroundTransition l sign j
        (chartBackgroundTruncation J hm l sign j 0 budget).terms.toList)
      ((T.geometry.room sign j).fringe) := by
  classical
  let Q := chartBackgroundTruncation J hm l sign j 0 budget
  have hterms : Q.terms.toList = [0] := by simp [Q, chartBackgroundTruncation]
  let f : PacketFormula (J.toCore hm) := PacketFormula.backgroundTransition l sign j Q.terms.toList
  have atoms : ∀ a, a ∈ f.atoms →
      a = .background sign j l ∨ a = .logarithm sign j j ∨
        a = .backgroundRaw l sign (PacketLabel.child j 0 0) := by
    intro a ha
    simp [f, hterms, PacketFormula.backgroundTransition, PacketFormula.sub,
      PacketFormula.neg, PacketFormula.sum, PacketFormula.atoms] at ha
    rcases ha with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have domains : ∀ a ∈ f.atoms, (T.geometry.room sign j).fringe ⊆ a.domain Ev := by
    intro a ha
    rcases atoms a ha with h | h | h
    · subst a
      exact fun z hz => hz.1
    · subst a
      exact fun z hz => hz.1
    · subst a
      intro z hz
      exact hE.backgroundRaw_domain l sign (PacketLabel.child j 0 0)
        (room_subset_chartPreimage (E := E) hroom sign j hz.1)
  refine formulaEvaluationOfLocalRepresentatives Ev f _ domains ?_ ?_
  · intro z hz r x
    simp [f, hterms, PacketFormula.backgroundTransition, PacketFormula.sub,
      PacketFormula.neg, PacketFormula.sum, PacketFormula.RegularAt]
  · intro z hz r
    funext x
    have hchild : (PacketLabel.child j 0 (0 : ℝ)).2 = 0 :=
      (packetChild_prefix_eq_zero j 0 0).mpr ⟨rfl, rfl⟩
    have hmemBG : PacketAtom.background sign j l ∈ f.atoms := by
      simp [f, hterms, PacketFormula.backgroundTransition, PacketFormula.sub,
        PacketFormula.neg, PacketFormula.sum, PacketFormula.atoms]
    have hmemRaw : PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 0) ∈ f.atoms := by
      simp [f, hterms, PacketFormula.backgroundTransition, PacketFormula.sub,
        PacketFormula.neg, PacketFormula.sum, PacketFormula.atoms]
    have hbg : localFormulaValue Ev f z r (.background sign j l) x =
        E.background (complexOrdinaryPart x) l := by
      simp only [localFormulaValue, dif_pos hmemBG]
      change ((J.toCore hm).background sign j l).value
        (r ⟨.background sign j l,
          by simpa only [List.mem_toFinset] using hmemBG⟩).representative x = _
      exact toCore_background_value J hm sign j l _ x
    have hraw : localFormulaValue Ev f z r
        (.backgroundRaw l sign (PacketLabel.child j 0 0)) x =
        E.background (complexOrdinaryPart x) l := by
      let rr := r ⟨PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 0),
        by simpa only [List.mem_toFinset] using hmemRaw⟩
      have rr' : RepresentativeAt (flagBackgroundRaw E l (PacketLabel.child j 0 0))
          (Ev.backgroundRaw l sign (PacketLabel.child j 0 0)).lift (T.input z) := by
        simpa [PacketAtom.function, PacketAtom.evaluation, FlagRawJet.toCore,
          flagBackgroundAtlas] using rr
      simp only [localFormulaValue, dif_pos hmemRaw]
      change (if (PacketLabel.child j 0 0).2 = 0 then
        E.background (complexOrdinaryPart x) l else 0) = _
      simp [hchild]
    simp only [f, hterms, PacketFormula.backgroundTransition, PacketFormula.sub,
      PacketFormula.neg, PacketFormula.sum] at hbg hraw ⊢
    simp [PacketFormula.eval, PacketFormula.sum, List.foldr, hbg, hraw]

/-- A local formula evaluation of a nonzero background-label transition. -/
private noncomputable def chartBackgroundLabelTransitionEvaluation
    (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {seed Ev : PacketEvaluation (J.toCore hm) T}
    (hE : ChartReevaluation J hm T seed Ev) (hroom : R.ordinary.larger ⊆ E.domain)
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (hα : α ≠ 0)
    (budget : ℝ) :
    FormulaEvaluation Ev
      (PacketFormula.backgroundLabelTransition l sign j α
        (chartBackgroundTruncation J hm l sign j α budget).terms.toList)
      ((T.geometry.room sign j).fringe) := by
  classical
  let Q := chartBackgroundTruncation J hm l sign j α budget
  have hterms : Q.terms.toList = [0] := by simp [Q, chartBackgroundTruncation]
  let f : PacketFormula (J.toCore hm) :=
    PacketFormula.backgroundLabelTransition l sign j α Q.terms.toList
  have atoms : ∀ a, a ∈ f.atoms →
      a = .backgroundRaw l sign ⟨j.castSucc, α⟩ ∨ a = .logarithm sign j j ∨
        a = .backgroundRaw l sign (PacketLabel.child j α 0) := by
    intro a ha
    simp [f, hterms, PacketFormula.backgroundLabelTransition, PacketFormula.sub,
      PacketFormula.neg, PacketFormula.sum, PacketFormula.atoms] at ha
    rcases ha with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have domains : ∀ a ∈ f.atoms, (T.geometry.room sign j).fringe ⊆ a.domain Ev := by
    intro a ha
    rcases atoms a ha with h | h | h
    · subst a
      intro z hz
      exact hE.backgroundRaw_domain l sign ⟨j.castSucc, α⟩
        (room_subset_chartPreimage (E := E) hroom sign j hz.1)
    · subst a
      exact fun z hz => hz.1
    · subst a
      intro z hz
      exact hE.backgroundRaw_domain l sign (PacketLabel.child j α 0)
        (room_subset_chartPreimage (E := E) hroom sign j hz.1)
  refine formulaEvaluationOfLocalRepresentatives Ev f _ domains ?_ ?_
  · intro z hz r x
    simp [f, hterms, PacketFormula.backgroundLabelTransition, PacketFormula.sub,
      PacketFormula.neg, PacketFormula.sum, PacketFormula.RegularAt]
  · intro z hz r
    funext x
    have hchild : (PacketLabel.child j α (0 : ℝ)).2 ≠ 0 := by
      intro hc
      have h := (packetChild_prefix_eq_zero j α 0).mp hc
      exact hα h.1
    have hmemRaw : PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩ ∈ f.atoms := by
      simp [f, hterms, PacketFormula.backgroundLabelTransition, PacketFormula.sub,
        PacketFormula.neg, PacketFormula.sum, PacketFormula.atoms]
    have hmemChild : PacketAtom.backgroundRaw l sign (PacketLabel.child j α 0) ∈ f.atoms := by
      simp [f, hterms, PacketFormula.backgroundLabelTransition, PacketFormula.sub,
        PacketFormula.neg, PacketFormula.sum, PacketFormula.atoms]
    have hraw : localFormulaValue Ev f z r
        (.backgroundRaw l sign ⟨j.castSucc, α⟩) x = 0 := by
      let rr := r ⟨PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩,
        by simpa only [List.mem_toFinset] using hmemRaw⟩
      have rr' : RepresentativeAt (flagBackgroundRaw E l ⟨j.castSucc, α⟩)
          (Ev.backgroundRaw l sign ⟨j.castSucc, α⟩).lift (T.input z) := by
        simpa [PacketAtom.function, PacketAtom.evaluation, FlagRawJet.toCore,
          flagBackgroundAtlas] using rr
      simp only [localFormulaValue, dif_pos hmemRaw]
      change (if α = 0 then E.background (complexOrdinaryPart x) l else 0) = _
      simp [hα]
    have hchildRaw : localFormulaValue Ev f z r
        (.backgroundRaw l sign (PacketLabel.child j α 0)) x = 0 := by
      let rr := r ⟨PacketAtom.backgroundRaw l sign (PacketLabel.child j α 0),
        by simpa only [List.mem_toFinset] using hmemChild⟩
      have rr' : RepresentativeAt (flagBackgroundRaw E l (PacketLabel.child j α 0))
          (Ev.backgroundRaw l sign (PacketLabel.child j α 0)).lift (T.input z) := by
        simpa [PacketAtom.function, PacketAtom.evaluation, FlagRawJet.toCore,
          flagBackgroundAtlas] using rr
      simp only [localFormulaValue, dif_pos hmemChild]
      change (if (PacketLabel.child j α 0).2 = 0 then
        E.background (complexOrdinaryPart x) l else 0) = _
      simp [hchild]
    simp only [f, hterms, PacketFormula.backgroundLabelTransition, PacketFormula.sub,
      PacketFormula.neg, PacketFormula.sum] at hraw hchildRaw ⊢
    simp [PacketFormula.eval, PacketFormula.sum, List.foldr, hraw, hchildRaw]

private lemma chartBackgroundTruncation_positive (J : FlagRawJet A word array E) (hm : 0 < m)
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ) :
    0 < (chartBackgroundTruncation J hm l sign j α M).cutoff := by
  change 0 < max 0 M + 1
  have h := le_max_left (0 : ℝ) M
  linarith

/- The source package retains its numerical transport for all levels before the decomposition
is selected. The raw case copies the input sources; background cases have count zero. The fixed
background logarithmic budget is added to the numerical event's constant, while the original
precision and source prefactor are unchanged. -/
/-- Raw-label bounds of a primitive on a chart re-evaluation whose seed covers the demands on the
windows of the bounds' threshold give a same-family response with full differentiated bounds and
every column safe; the chart background packets contribute bounded holomorphic jets only.
Source: `03-separation.tex:91–205`; `04-calculus.tex:90–158`. -/
private theorem sameFamilyResponse_of_rawBounds_cover (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (seed E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i))
    (hE : ∀ i, ChartReevaluation J hm (T.test i) (seed i) (E' i))
    (hroom : R.ordinary.larger ⊆ E.domain)
    (hjets : ∃ M : ℝ, ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    (B : RawPacketBounds T E') (hB : B.EveryColumn)
    (hcov : ∀ i z, (T.test i).InWindow B.threshold z.re →
      (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z) :
    Nonempty (SameFamilyResponse (J.toCore hm) T seed) := by
  obtain ⟨M₀, hM₀⟩ := hjets
  let M : ℝ := max 0 M₀
  have hM0 : 0 ≤ M := le_max_left _ _
  have hM : ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M := by
    intro l w hw x hx
    exact (hM₀ l w hw x hx).trans (le_max_right _ _)
  let L := backgroundLogBound M
  have hL0 : 0 ≤ L := backgroundLogBound_nonneg M
  let pkg := fun i sign j a ha wd hwd direction =>
    rawAssemblySourcePackage J hm T seed E' hE hroom hM0 hM B i sign j a ha wd hwd direction
  let U₀ := uniformBoundsOfRawBounds J hm T seed E' hE hroom hM0 hM B hcov
  let U : UniformPacketBounds T E' := {
    U₀ with
    sources := fun i sign j a ha wd hwd direction =>
      (pkg i sign j a ha wd hwd direction).1
    source_count := fun i sign j a ha wd hwd direction =>
      (pkg i sign j a ha wd hwd direction).2.good.count_le
    source_precision := fun i sign j a ha wd hwd direction q =>
      (pkg i sign j a ha wd hwd direction).2.good.precision q
    source_prefactor := fun i sign j a ha wd hwd direction q =>
      (pkg i sign j a ha wd hwd direction).2.good.prefactor q
    source_cost_lower := fun i sign j a ha wd hwd direction q =>
      (pkg i sign j a ha wd hwd direction).2.good.cost_lower q
  }
  let lossData : FixedSourceLossData T E' U := {
    normalization := B.normalization
    joinWeight := 0
    joinWeight_nonnegative := le_rfl
    joinReserve := 1 / 2
    joinReserve_positive := by norm_num
    joinReserve_lt_one := by norm_num
    join_precision_room := by
      intro s j hj
      have hnone := (pkg s.member s.sign s.band s.atom s.requested s.word
        s.word_requested s.direction).2.source_cutoff s.index
      change s.term.mechanism.joinIndex = none at hnone
      rw [hnone] at hj
      cases hj
  }
  let Kbase : ℝ := B.constant + L
  have hKbase : 0 ≤ Kbase := add_nonneg B.constant_positive.le hL0
  have lossEvent : FixedSourceLossEvent T E' U lossData := by
    intro epsilon hepsilon
    obtain ⟨c₀, H₀, hH₀, hlevel⟩ := B.sourceLossEvent epsilon hepsilon
    refine ⟨c₀ + Kbase, H₀, hH₀, ?_⟩
    intro c H hc hH
    obtain ⟨hcnon, hinput⟩ := hlevel (c - Kbase) H (by linarith) hH
    refine ⟨by linarith, ?_⟩
    intro hbaseline
    have hbaselineB : ∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons := hbaseline
    have hn := hinput hbaselineB
    have facts : ∀ s : PacketSourceIndex U,
        RawAssemblyNumericalFacts B s.member s.sign s.band s.atom s.word s.direction
          (U.sources s.member s.sign s.band s.atom s.requested s.word s.word_requested s.direction)
          epsilon c H := by
      intro s
      simpa only [Kbase, L, sub_add_cancel] using
        (pkg s.member s.sign s.band s.atom s.requested s.word
          s.word_requested s.direction).2.numerical epsilon (c - Kbase) H hcnon hn
    refine {
      cost_large := ?_
      cutoff_raw_loss := ?_
      cutoff_background_raw_loss := ?_
      cutoff_background_loss := ?_
      cutoff_rule_loss := ?_
      cutoff_normalization_loss := ?_
      cutoff_scale_loss := ?_
      join_normalization_loss := ?_
      later_join_normalization_loss := ?_
      join_factor_loss := ?_ }
    · intro s z hz hr
      exact (facts s).cost_large s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
    · intro s hnone sign' α' wd hwd z hz hr hdem hdom
      have hα' := hdem.requestedMainLabel
      exact (facts s).raw_loss s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2 sign' α' hα' wd hwd hdom
    · intro s hnone sign' j' α' l hlabel wd hwd z hz hr _hdem hdom
      exact (facts s).background_raw_loss s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
        sign' j' α' l hlabel wd hwd hdom
    · intro s hnone l wd hwd z hz hr
      exact (facts s).background_loss s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2 l wd hwd
    · intro s cutoff r hr' hd hl cos hcut hmech wd hwd z hz hr
      exact (facts s).rule_loss s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
        cutoff r hr' hd hl cos hcut hmech wd hwd
    · intro s hnone r hr' hband wd hwd z hz hr
      exact (facts s).normalization_loss s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2 r hr' hband wd hwd
    · intro s hnone sign' j' l hjl z hz hr hroom'
      exact (facts s).scale_loss s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2 sign' j' l hjl hroom'
    · intro s j hj
      have hnone := (pkg s.member s.sign s.band s.atom s.requested s.word
        s.word_requested s.direction).2.source_cutoff s.index
      change s.term.mechanism.joinIndex = none at hnone
      rw [hnone] at hj
      cases hj
    · intro s j hj
      have hnone := (pkg s.member s.sign s.band s.atom s.requested s.word
        s.word_requested s.direction).2.source_cutoff s.index
      change s.term.mechanism.joinIndex = none at hnone
      rw [hnone] at hj
      cases hj
    · intro s j hj
      have hnone := (pkg s.member s.sign s.band s.atom s.requested s.word
        s.word_requested s.direction).2.source_cutoff s.index
      change s.term.mechanism.joinIndex = none at hnone
      rw [hnone] at hj
      cases hj
  let D : DifferentiatedPacketBounds T E' := {
    toUniformPacketBounds := U
    fixedSourceLossData := lossData
    sourceLossEvent := lossEvent
    background_transition := by
      intro l sign j t ht _hmt
      let Q := chartBackgroundTruncation J hm l sign j 0 t.budget
      refine {
        truncation := Q
        cutoff_positive := chartBackgroundTruncation_positive J hm l sign j 0 t.budget
        truncation_terms := ?_
        evaluation := fun i =>
          (chartBackgroundTransitionEvaluation J hm (hE i) hroom l sign j t.budget).restrict
            fun _ hz => hz.1
        estimate := ?_
        zero_child := ?_
      }
      · intro a ha
        exact (Q.exact_terms a).mp ha |>.2
      · intro i wd hwd z hz
        have hzero : (chartBackgroundTransitionEvaluation J hm (hE i) hroom
            l sign j t.budget).jet wd z = 0 := rfl
        show ‖(chartBackgroundTransitionEvaluation J hm (hE i) hroom
            l sign j t.budget).jet wd z‖ ≤ _
        rw [hzero, norm_zero]
        exact mul_nonneg U.constant_positive.le (Real.exp_pos _).le
      · intro i hnext wd hwd z hz
        have hzpre := room_subset_chartPreimage (E := E) hroom sign j hz.1.1
        have hchild : (PacketLabel.child j 0 (0 : ℝ)).2 = 0 :=
          (packetChild_prefix_eq_zero j 0 0).mpr ⟨rfl, rfl⟩
        have hvalue : (flagBackgroundRaw E l (PacketLabel.child j 0 0)).value none =
            fun x => E.background (complexOrdinaryPart x) l := by
          funext x
          rw [flagBackgroundRaw_value]
          simp [hchild]
        rw [(hE i).backgroundRaw_jet l sign (PacketLabel.child j 0 0) wd z hzpre,
          (hE i).background_jet sign ⟨j.val + 1, hnext⟩ l wd z hzpre, hvalue]
    background_label_transition := by
      intro l sign j α t ht hα hlabel
      let Q := chartBackgroundTruncation J hm l sign j α t.budget
      refine {
        truncation := Q
        truncation_terms := ?_
        evaluation := fun i =>
          (chartBackgroundLabelTransitionEvaluation J hm (hE i) hroom l sign j α hα
            t.budget).restrict fun _ hz => hz.1
        estimate := ?_
      }
      · intro a ha
        exact (Q.exact_terms a).mp ha |>.2
      · intro i wd hwd z hz
        have hzero : (chartBackgroundLabelTransitionEvaluation J hm (hE i) hroom
            l sign j α hα t.budget).jet wd z = 0 := rfl
        show ‖(chartBackgroundLabelTransitionEvaluation J hm (hE i) hroom
            l sign j α hα t.budget).jet wd z‖ ≤ _
        rw [hzero, norm_zero]
        exact mul_nonneg U.constant_positive.le (Real.exp_pos _).le
    differentiated_background_join := by
      intro i sign j hnext l wd hwd z hz hready
      have hzpre := room_subset_chartPreimage (E := E) hroom sign j hz.1
      rw [(hE i).background_jet sign j l wd z hzpre,
        (hE i).background_jet sign ⟨j.val + 1, hnext⟩ l wd z hzpre,
        sub_self, norm_zero]
      exact mul_nonneg U.constant_positive.le (Real.exp_pos _).le
  }
  refine ⟨{
    evaluation := E'
    bounds := D
    lifts := fun i sign j => congrFun (congrFun (hE i).lift sign) j
    cutoff_overlap := fun i c wd z h1 h2 => (hE i).cutoff_overlap c wd z h1 h2
    safe := ?_
  }⟩
  intro i u hstart hready
  exact safeColumn_of_rawSafe J hm B i hL0 (hB i u hstart hready) (seedRawDomain J hm hE B hcov i)
    (fun sign j z hz hr => B.scale_large i sign j z hz hr)
    (fun sign j hj z hzcol hzdom hr =>
      B.scale_large_entering i sign j hj z hzcol hzdom hr)
    (by
      intro sign j α l hlabel wd hwd z hz hzu hr
      exact logPlusNorm_le_backgroundLogBound
        (backgroundRaw_jet_norm_le J hm (hE i) hroom hM0 hM α l hwd
          (BandRoom.belowSide_subset_domain _ hz)))
    (by
      intro sign j hj α l hlabel hEnter wd hwd z hzcol hzdom hr hwindow
      exact logPlusNorm_le_backgroundLogBound
        (backgroundRaw_jet_norm_le J hm (hE i) hroom hM0 hM α l hwd hzdom))

/-- A raw source asked on the smaller ready set of a larger threshold.
Source: 03-separation.tex:91–112,174–205. -/
private def packetSourceRaise {Tag : Type} {C' : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {Ev : PacketEvaluation C' T}
    {sign : Bool} {j : Fin m} {H H' : RateThreshold m} (s : PacketSource Ev sign j H)
    (hReady : ∀ u, H'.Ready T.path u → H.Ready T.path u) : PacketSource Ev sign j H' where
  mechanism := s.mechanism
  value := s.value
  support := s.support
  cost := s.cost
  costLower := s.costLower
  costLower_positive := s.costLower_positive
  cost_comparison := fun z hz hr hv => s.cost_comparison z hz (hReady z.re hr) hv
  cost_positive := fun z hz hr hv => s.cost_positive z hz (hReady z.re hr) hv
  prefactor := s.prefactor
  prefactor_positive := s.prefactor_positive
  precision := s.precision
  precision_positive := s.precision_positive
  estimate := fun z hz hr => s.estimate z hz (hReady z.re hr)

/-- The same decomposition on the smaller paid region of a larger threshold.
Source: 03-separation.tex:91–112,174–205. -/
private def sourceDecompositionRaise {Tag : Type} {C' : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {Ev : PacketEvaluation C' T}
    {sign : Bool} {j : Fin m} {atom : PacketAtom C'} {wd : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)} {H H' : RateThreshold m}
    (D : SourceDecomposition Ev sign j atom wd direction H)
    (hReady : ∀ u, H'.Ready T.path u → H.Ready T.path u) :
    SourceDecomposition Ev sign j atom wd direction H' where
  count := D.count
  source := fun q => packetSourceRaise (D.source q) hReady
  atom_domain := fun _ hz =>
    D.atom_domain (PacketTest.sourceRegion_mono (fun _ _ _ _ h => h) le_rfl hReady hz)
  exact_sum := fun z hz =>
    D.exact_sum z (PacketTest.sourceRegion_mono (fun _ _ _ _ h => h) le_rfl hReady hz)
  root_count := D.root_count

/-- A raw-safe column stays raw-safe for a larger threshold. -/
private theorem rawSafeColumnRaise {Tag : Type} {C' : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {Ev : PacketEvaluation C' T}
    {H H' : RateThreshold m} {K u : ℝ} (sc : RawSafeColumn Ev H K u)
    (hReady : ∀ v, H'.Ready T.path v → H.Ready T.path v) : RawSafeColumn Ev H' K u where
  growth := fun sign j α hα wd hw z hz admitted hzu hr =>
    sc.growth sign j α hα wd hw z hz admitted hzu (hReady z.re hr)
  entering := fun sign j h α hα hex wd hw z hzc hzd admitted hr hlog =>
    sc.entering sign j h α hα hex wd hw z hzc hzd admitted (hReady z.re hr) hlog

/-- The same transition on the smaller admitted fringe of a larger threshold. -/
private def uniformTransitionRaise {R : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b R ι} {Tag : Type} {C' : PacketCore Tag F n b}
    {Ev : ∀ i, PacketEvaluation C' (T.test i)} {t : TransitionRequest m} {H H' : RateThreshold m}
    {K : ℝ} (tr : UniformTransition T Ev t H K)
    (hReady : ∀ i u, H'.Ready (T.test i).path u → H.Ready (T.test i).path u) :
    UniformTransition T Ev t H' K where
  truncation := tr.truncation
  truncation_terms := tr.truncation_terms
  evaluation := fun i => (tr.evaluation i).restrict
    (PacketTest.admittedRegion_mono (fun _ h => h) le_rfl (hReady i))
  estimate := fun i wd hw z hz =>
    tr.estimate i wd hw z (PacketTest.admittedRegion_mono (fun _ h => h) le_rfl (hReady i) hz)

/-- Raw bounds at the threshold made of their own comparisons followed by further comparisons
whose expressions are those of the family: every estimate is asked on a smaller ready set, while
the constants, sources, transitions and loss events stay those of the given bounds.
Source: 03-separation.tex:91–112,174–205; 04-calculus.tex:101–127. -/
private def rawPacketBoundsRaise {Tag : Type} {C' : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation C' (T.test i)} (B : RawPacketBounds T Ev) (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) :
    RawPacketBounds T Ev :=
  let H' : RateThreshold m := ⟨B.threshold.comparisons ++ H.comparisons⟩
  have hB : ∀ i u, H'.Ready (T.test i).path u → B.threshold.Ready (T.test i).path u :=
    fun _ _ hr e he => hr e (List.mem_append_left _ he)
  { constant := B.constant
    constant_positive := B.constant_positive
    threshold := H'
    threshold_expressions := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact B.threshold_expressions e he
      · exact hH e he
    comparisons_diverge := by
      intro i e he
      rcases List.mem_append.mp he with he | he
      · exact B.comparisons_diverge i e he
      · obtain ⟨t, ht, heq⟩ := hH e he
        rw [heq]
        exact T.comparisons_diverge i t ht
    scale_large := fun i sign j z hz hr => B.scale_large i sign j z hz (hB i _ hr)
    scale_large_entering := fun i sign j h z hzc hzd hr =>
      B.scale_large_entering i sign j h z hzc hzd (hB i _ hr)
    raw_growth := fun i sign j α hα wd hw z hz admitted hr => B.raw_growth i sign j α hα wd hw z hz admitted (hB i _ hr)
    side_growth := fun i sign j α hα wd hw z hz admitted hr =>
      B.side_growth i sign j α hα wd hw z hz admitted (hB i _ hr)
    raw_safe := by
      intro i a ha hIcc
      obtain ⟨u, hu, hsc⟩ := B.raw_safe i a ha (fun u hu => hB i u (hIcc u hu))
      exact ⟨u, hu, rawSafeColumnRaise hsc (hB i)⟩
    transition := fun t ht => uniformTransitionRaise (B.transition t ht) hB
    normalization := B.normalization
    sourceCount := B.sourceCount
    sourcePrecision := B.sourcePrecision
    sourcePrecision_positive := B.sourcePrecision_positive
    sources := fun i sign j α hα wd hw direction =>
      sourceDecompositionRaise (B.sources i sign j α hα wd hw direction) (hB i)
    source_cutoff := fun i sign j α hα wd hw direction q =>
      B.source_cutoff i sign j α hα wd hw direction q
    source_count := fun i sign j α hα wd hw direction =>
      B.source_count i sign j α hα wd hw direction
    source_precision := fun i sign j α hα wd hw direction q =>
      B.source_precision i sign j α hα wd hw direction q
    source_prefactor := fun i sign j α hα wd hw direction q =>
      B.source_prefactor i sign j α hα wd hw direction q
    source_cost_lower := fun i sign j α hα wd hw direction q =>
      B.source_cost_lower i sign j α hα wd hw direction q
    sourceLossEvent := by
      intro epsilon hepsilon
      obtain ⟨K₀, H₀, hallowed, htail⟩ := B.sourceLossEvent epsilon hepsilon
      refine ⟨K₀, H₀, hallowed, ?_⟩
      intro K H₁ hK hH₁
      obtain ⟨hKnn, hbounds⟩ := htail K H₁ hK hH₁
      refine ⟨hKnn, fun hcmp => ?_⟩
      have losses := hbounds (fun e he => hcmp e (List.mem_append_left _ he))
      exact ⟨losses.cost_large, losses.raw_loss, losses.rule_loss, losses.normalization_loss,
        losses.scale_loss⟩ }

private theorem rawPacketBoundsRaise_ready_left {Tag : Type} {C' : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation C' (T.test i)} (B : RawPacketBounds T Ev) (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) {P : FreePath F} {u : ℝ}
    (hr : (rawPacketBoundsRaise B H hH).threshold.Ready P u) : B.threshold.Ready P u :=
  fun e he => hr e (List.mem_append_left _ he)

private theorem rawPacketBoundsRaise_ready_right {Tag : Type} {C' : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation C' (T.test i)} (B : RawPacketBounds T Ev) (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) {P : FreePath F} {u : ℝ}
    (hr : (rawPacketBoundsRaise B H hH).threshold.Ready P u) : H.Ready P u :=
  fun e he => hr e (List.mem_append_right _ he)

private theorem rawPacketBoundsRaise_everyColumn {Tag : Type} {C' : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation C' (T.test i)} (B : RawPacketBounds T Ev) (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1)
    (hB : B.EveryColumn) : (rawPacketBoundsRaise B H hH).EveryColumn := by
  intro i u hs hr
  exact rawSafeColumnRaise (hB i u hs (rawPacketBoundsRaise_ready_left B H hH hr))
    (fun v hv => rawPacketBoundsRaise_ready_left B H hH hv)

/-- Raw-label bounds of a primitive on a chart re-evaluation give a same-family response with full
differentiated bounds and every column safe; the chart background packets contribute bounded holomorphic
jets only. Source: `03-separation.tex:91–205`; `04-calculus.tex:90–158`. -/
theorem sameFamilyResponse_of_rawBounds (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (seed E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i))
    (hE : ∀ i, ChartReevaluation J hm (T.test i) (seed i) (E' i))
    (hroom : R.ordinary.larger ⊆ E.domain)
    (hjets : ∃ M : ℝ, ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    (B : RawPacketBounds T E') (hB : B.EveryColumn)
    (hseed : ∀ i sign j z, z ∈ ((T.test i).geometry.room sign j).domain →
      (seed i).coverageThreshold.Ready (T.test i).path z.re) :
    Nonempty (SameFamilyResponse (J.toCore hm) T seed) := by
  refine sameFamilyResponse_of_rawBounds_cover J hm T seed E' hE hroom hjets B hB ?_
  intro i z hwin
  refine ⟨fun sign α hdem => ?_, fun v hv l hb ho hz => ?_⟩
  · obtain ⟨s, j, hzr⟩ := room_of_mainDemand hdem
    exact (coverAt_of_window (seed i) ⟨hwin.1, hseed i s j z hzr⟩).1 sign α hdem
  · exact (coverAt_of_window (seed i) ⟨hwin.1, hseed i _ _ z
      ((T.test i).ownerRegion_subset_domain _ _ _ hz)⟩).2 v hv l hb ho hz

/-- Raw-label bounds of a primitive on a chart re-evaluation of a seed that covers the demands on
the working windows of a threshold whose expressions are those of the family give a same-family
response with full differentiated bounds and every column safe. The response threshold retains the
comparisons of the raw bounds and of that coverage threshold.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,90–158`. -/
theorem sameFamilyResponse_of_rawBounds_window (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (seed E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i))
    (hE : ∀ i, ChartReevaluation J hm (T.test i) (seed i) (E' i))
    (hroom : R.ordinary.larger ⊆ E.domain)
    (hjets : ∃ M : ℝ, ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    (B : RawPacketBounds T E') (hB : B.EveryColumn)
    (hcover : ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (z : ℂ), (T.test i).InWindow H z.re →
        (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z) :
    Nonempty (SameFamilyResponse (J.toCore hm) T seed) := by
  obtain ⟨H, hH, hcovH⟩ := hcover
  exact sameFamilyResponse_of_rawBounds_cover J hm T seed E' hE hroom hjets
    (rawPacketBoundsRaise B H hH) (rawPacketBoundsRaise_everyColumn B H hH hB)
    (fun i z hwin => hcovH i z ⟨hwin.1, rawPacketBoundsRaise_ready_right B H hH hwin.2⟩)

end Hilbert16.OneRateLayers
