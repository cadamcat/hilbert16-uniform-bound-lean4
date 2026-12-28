import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveLimitJoint
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RootGrowth
import Hilbert16.CleanRoom.Calculus.WordZeroCoefficient
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.Pending.InitialChartData
/-! # The zero coefficients of the words on a ball about the germ

The jets of an ordinary word of the extension of an analytic function of the ordinary coordinates are the jets of the
word in the ordinary coordinates at the ordinary part (`complexIndependentJet_extension_eqOn`); on real points near the
germ they represent the germ differentiated along the word, the last slot first (`germ_complexIndependentJet`). The zero
coefficient of the packet of a word of a positive packet is the zero coefficient of the packet differentiated along the
word (`retainedWordPacket_zero_coefficient`). Two analytic functions with the same real germ agree on every preconnected
open set about the germ in both domains (`ordinaryCoefficient_eqOn_of_realGerm'`). So on one ball about the germ, inside
the domains of the zero coefficients of the finitely many words up to a length, the zero coefficient of the packet of an
ordinary word is the jet of the word of the zero coefficient of the packet.
Source: `04-calculus.tex:90–109,245–277,356–402,561–571`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.ExactZeroCharts

section Jets

variable {n k : ℕ}

/-- The ordinary part of a point of the product space. -/
def ordinaryPart (y : ComplexSpace (n + k)) : ComplexSpace n := fun l => y (Fin.castAdd k l)

/-- The real points as a real linear map into the complex points. -/
def complexifyCLM : Space n →L[ℝ] ComplexSpace n :=
  ContinuousLinearMap.pi fun l => Complex.ofRealCLM.comp (ContinuousLinearMap.proj l)

theorem complexifyCLM_apply (t : Space n) : (complexifyCLM : Space n →L[ℝ] ComplexSpace n) t = complexify t := rfl

/-- An ordinary word read in the ordinary coordinates. -/
def ordinaryWordOf (w : List (ComplexDerivativeSlot (n + k))) (h : OrdinaryDerivativeWord w) :
    List (ComplexDerivativeSlot n) :=
  w.pmap (fun s hs => ((⟨s.1.val, hs⟩ : Fin n), s.2)) h

theorem ordinaryPart_single {j : Fin (n + k)} (hj : j.val < n) (c : ℂ) :
    ordinaryPart (Pi.single j c : ComplexSpace (n + k)) = Pi.single (⟨j.val, hj⟩ : Fin n) c := by
  funext l
  have key : (Fin.castAdd k l = j) ↔ (l = ⟨j.val, hj⟩) := by
    constructor
    · intro h
      apply Fin.ext
      have h' := congrArg Fin.val h
      simpa using h'
    · intro h
      apply Fin.ext
      rw [h]
      simp
  simp only [ordinaryPart, Pi.single_apply, key]

/-- The jets of an ordinary word of the extension of an analytic function are the jets of the word in the ordinary
coordinates at the ordinary part. -/
theorem complexIndependentJet_extension_eqOn {g : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hU : IsOpen U) (hg : AnalyticOnNhd ℂ g U) :
    ∀ (w : List (ComplexDerivativeSlot (n + k))) (h : OrdinaryDerivativeWord w),
      EqOn (complexIndependentJet w (ordinaryCoefficientExtension g))
        (fun y => complexIndependentJet (ordinaryWordOf w h) g (ordinaryPart y)) (ordinaryPart ⁻¹' U)
  | [], _ => fun _ _ => rfl
  | (j, im) :: rest, h => by
    have hj : j.val < n := h (j, im) (List.mem_cons_self ..)
    have hrest : OrdinaryDerivativeWord rest := fun s hs => h s (List.mem_cons_of_mem _ hs)
    have ih := complexIndependentJet_extension_eqOn hU hg rest hrest
    have hopen : IsOpen (ordinaryPart ⁻¹' U : Set (ComplexSpace (n + k))) :=
      hU.preimage (ordinaryPartCLM n k).continuous
    intro y hy
    have hev : complexIndependentJet rest (ordinaryCoefficientExtension g) =ᶠ[𝓝 y]
        (fun y => complexIndependentJet (ordinaryWordOf rest hrest) g (ordinaryPart y)) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hy) ih
    have hdiff : DifferentiableAt ℝ (complexIndependentJet (ordinaryWordOf rest hrest) g) (ordinaryPart y) :=
      ((analyticOnNhd_complexIndependentJet hU hg _ _ hy).differentiableAt).restrictScalars ℝ
    have hfd : fderiv ℝ (fun y => complexIndependentJet (ordinaryWordOf rest hrest) g (ordinaryPart y)) y =
        (fderiv ℝ (complexIndependentJet (ordinaryWordOf rest hrest) g) (ordinaryPart y)).comp
          (ordinaryPartCLM n k) :=
      (hdiff.hasFDerivAt.comp y (ordinaryPartCLM n k).hasFDerivAt).fderiv
    show fderiv ℝ (complexIndependentJet rest (ordinaryCoefficientExtension g)) y
        (Pi.single j (if im then Complex.I else 1)) =
      fderiv ℝ (complexIndependentJet (ordinaryWordOf rest hrest) g) (ordinaryPart y)
        (Pi.single (⟨j.val, hj⟩ : Fin n) (if im then Complex.I else 1))
    rw [hev.fderiv_eq (𝕜 := ℝ), hfd, ContinuousLinearMap.comp_apply]
    change fderiv ℝ (complexIndependentJet (ordinaryWordOf rest hrest) g) (ordinaryPart y)
        (ordinaryPart (Pi.single j (if im then Complex.I else 1))) = _
    rw [ordinaryPart_single hj]

/-- On real points near the germ, the jets of an ordinary word of an analytic function represent its germ
differentiated along the word, the last slot first. -/
theorem germ_complexIndependentJet {b : Space n} {g : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hU : IsOpen U) (hb : complexify b ∈ U) (hg : AnalyticOnNhd ℂ g U) {c : ComplexOrdinaryGerm b}
    (hc : ((fun t : Space n => g (complexify t)) : Germ (𝓝 b) ℂ) = c.val) :
    ∀ (w : List (ComplexDerivativeSlot (n + k))) (h : OrdinaryDerivativeWord w),
      ((fun t : Space n => complexIndependentJet (ordinaryWordOf w h) g (complexify t)) : Germ (𝓝 b) ℂ) =
        (JointGrowth.wordSlotDerivative w c).val
  | [], _ => hc
  | (j, im) :: rest, h => by
    have hj : j.val < n := h (j, im) (List.mem_cons_self ..)
    have hrest : OrdinaryDerivativeWord rest := fun s hs => h s (List.mem_cons_of_mem _ hs)
    have ih := germ_complexIndependentJet hU hb hg hc rest hrest
    set F := complexIndependentJet (ordinaryWordOf rest hrest) g with hF
    have hFan : AnalyticOnNhd ℂ F U := analyticOnNhd_complexIndependentJet hU hg _
    have hstep : JointGrowth.wordSlotDerivative ((j, im) :: rest) c =
        coefficientSlotDerivative (j, im) (JointGrowth.wordSlotDerivative rest c) := rfl
    have hFa : AnalyticAt ℝ (fun s : Space n => F (complexify s)) b :=
      ((hFan _ hb).restrictScalars (𝕜 := ℝ)).comp ((complexifyCLM (n := n)).analyticAt b)
    have hd : JointGrowth.wordSlotDerivative rest c = ComplexOrdinaryGerm.ofFun _ hFa :=
      Subtype.ext ih.symm
    have hdir : (ComplexOrdinaryGerm.directionalDerivative (Pi.single (⟨j.val, hj⟩ : Fin n) (1 : ℝ))
        (JointGrowth.wordSlotDerivative rest c)).val =
        ((fun t : Space n => fderiv ℝ (fun s : Space n => F (complexify s)) t (Pi.single ⟨j.val, hj⟩ 1)) :
          Germ (𝓝 b) ℂ) := by
      rw [hd, ComplexOrdinaryGerm.directionalDerivative_ofFun]
    rw [hstep]
    unfold coefficientSlotDerivative
    rw [dif_pos hj, Subring.coe_mul, hdir]
    show ((fun t : Space n => fderiv ℝ F (complexify t)
        (Pi.single (⟨j.val, hj⟩ : Fin n) (if im then Complex.I else 1))) : Germ (𝓝 b) ℂ) =
      ((fun _ : Space n => if im then Complex.I else (1 : ℂ)) : Germ (𝓝 b) ℂ) *
        ((fun t : Space n => fderiv ℝ (fun s : Space n => F (complexify s)) t (Pi.single ⟨j.val, hj⟩ 1)) :
          Germ (𝓝 b) ℂ)
    rw [← Germ.coe_mul]
    apply Germ.coe_eq.mpr
    have hcont : Continuous (fun t : Space n => complexify t) := (complexifyCLM (n := n)).continuous
    have hnear : ∀ᶠ t in 𝓝 b, complexify t ∈ U := hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds hb)
    filter_upwards [hnear] with t ht
    have hFd : DifferentiableAt ℂ F (complexify t) := (hFan _ ht).differentiableAt
    have hchain : fderiv ℝ (fun s : Space n => F (complexify s)) t =
        (fderiv ℝ F (complexify t)).comp (complexifyCLM (n := n)) :=
      ((hFd.restrictScalars ℝ).hasFDerivAt.comp t (complexifyCLM (n := n)).hasFDerivAt).fderiv
    have hsingle : (complexifyCLM (n := n)) (Pi.single (⟨j.val, hj⟩ : Fin n) (1 : ℝ)) =
        Pi.single (⟨j.val, hj⟩ : Fin n) (1 : ℂ) := by
      funext l
      rw [complexifyCLM_apply]
      by_cases hl : l = ⟨j.val, hj⟩
      · subst hl
        simp [complexify]
      · simp [complexify, hl]
    have hsm : (Pi.single (⟨j.val, hj⟩ : Fin n) (if im then Complex.I else 1) : ComplexSpace n) =
        (if im then Complex.I else 1) • Pi.single (⟨j.val, hj⟩ : Fin n) (1 : ℂ) := by
      funext l
      by_cases hl : l = ⟨j.val, hj⟩
      · subst hl
        simp
      · simp [Pi.single_apply, hl]
    show fderiv ℝ F (complexify t) (Pi.single (⟨j.val, hj⟩ : Fin n) (if im then Complex.I else 1)) =
      (if im then Complex.I else (1 : ℂ)) *
        fderiv ℝ (fun s : Space n => F (complexify s)) t (Pi.single ⟨j.val, hj⟩ 1)
    rw [hchain, ContinuousLinearMap.comp_apply, hsingle, fderiv_real_eq_complex_apply hFd,
      fderiv_real_eq_complex_apply hFd, hsm, map_smul, smul_eq_mul]

end Jets

/-- Two analytic functions with the same real germ agree on every preconnected open set about the germ inside both
domains (the proof of `AdditiveA.ordinaryCoefficient_eqOn_of_realGerm`). -/
theorem ordinaryCoefficient_eqOn_of_realGerm' {n : ℕ} {b : Space n}
    {c : ComplexOrdinaryGerm b} (C : OrdinaryCoefficient n b c)
    {U V : Set (ComplexSpace n)} {f : ComplexSpace n → ℂ}
    (hVopen : IsOpen V) (hVconnected : IsPreconnected V)
    (hbV : complexify b ∈ V) (hVU : V ⊆ U) (hVC : V ⊆ C.domain)
    (hf : AnalyticOnNhd ℂ f U)
    (hfgerm : ((fun t : Space n => f (complexify t)) : Germ (𝓝 b) ℂ) = c.val) :
    EqOn C.value f V := by
  have hrealGerm :
      ((fun t : Space n => C.value (complexify t)) : Germ (𝓝 b) ℂ) =
        ((fun t : Space n => f (complexify t)) : Germ (𝓝 b) ℂ) :=
    C.coefficient_germ.trans hfgerm.symm
  have hreal : ∀ᶠ t in 𝓝 b, C.value (complexify t) = f (complexify t) :=
    Germ.coe_eq.mp hrealGerm
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hreal
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp (hVopen.mem_nhds hbV)
  let r : ℝ := min ε ρ
  have hr : 0 < r := lt_min hε hρ
  have hballV : Metric.ball (complexify b) r ⊆ V :=
    (Metric.ball_subset_ball (min_le_right ε ρ)).trans hρsub
  have hCball : AnalyticOnNhd ℂ C.value (Metric.ball (complexify b) r) :=
    C.analytic.mono (hballV.trans hVC)
  have hfball : AnalyticOnNhd ℂ f (Metric.ball (complexify b) r) :=
    hf.mono (hballV.trans hVU)
  have hrealOn : ∀ x : Space n, (∀ i, ‖(x i : ℂ) - (b i : ℂ)‖ < r) →
      C.value (complexify x) = f (complexify x) := by
    intro x hx
    have hxnorm : ‖x - b‖ < r := by
      rw [← Hilbert16.ComplexExtension.norm_realIntoComplex_sub x b, pi_norm_lt_iff hr]
      intro i
      simpa [Hilbert16.ComplexExtension.realIntoComplex, Pi.sub_apply] using hx i
    exact hεsub (Metric.ball_subset_ball (min_le_left ε ρ)
      (Metric.mem_ball.mpr (by rwa [dist_eq_norm])))
  have hcomplexOn : ∀ z : ComplexSpace n, (∀ i, ‖z i - (b i : ℂ)‖ < r) →
      C.value z = f z :=
    Hilbert16.ComplexExtension.analytic_eq_of_real_eq b hr le_rfl hCball hfball hrealOn
  have hev : C.value =ᶠ[𝓝 (complexify b)] f := by
    filter_upwards [Metric.ball_mem_nhds (complexify b) hr] with z hz
    apply hcomplexOn z
    have hznorm : ‖z - complexify b‖ < r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    intro i
    have hi : ‖(z - complexify b) i‖ < r := (pi_norm_lt_iff hr).mp hznorm i
    simpa [complexify, Pi.sub_apply] using hi
  exact (C.analytic.mono hVC).eqOn_of_preconnected_of_eventuallyEq
    (hf.mono hVU) hVconnected hbV hev

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- In the chain of the words of a positive packet, the zero coefficients of the packets of the ordinary words up to a
length are the jets of the words of the zero coefficient of the packet on one ball about the germ. -/
theorem retainedChain_zeroCoefficientJetsOn (hm : 0 < m) (C : PacketCore Tag F n b) (D : PacketData C)
    (positive : C.tree.array.IsPositive) (L : ℕ) :
    ∃ V : Set (ComplexSpace n), IsOpen V ∧ complexify b ∈ V ∧
      ZeroCoefficientJetsOn (retainedChain hm C D positive) L V := by
  classical
  set U₀ : Set (ComplexSpace n) := (C.coefficient true 0).domain with hU₀
  set W : Set (List (ComplexDerivativeSlot (n + k))) := {w | w.length ≤ L} with hW
  have hWfin : W.Finite := List.finite_length_le _ L
  set U : Set (ComplexSpace n) :=
    U₀ ∩ ⋂ w ∈ W, ((JointGrowth.retainedWordPacket hm C D w).1.coefficient true 0).domain with hU
  have hUopen : IsOpen U :=
    (C.coefficient true 0).domain_open.inter
      (hWfin.isOpen_biInter fun w _ => ((JointGrowth.retainedWordPacket hm C D w).1.coefficient true 0).domain_open)
  have hbU : complexify b ∈ U :=
    ⟨(C.coefficient true 0).contains_germ, Set.mem_iInter₂.mpr fun w _ =>
      ((JointGrowth.retainedWordPacket hm C D w).1.coefficient true 0).contains_germ⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUopen (complexify b) hbU
  refine ⟨Metric.ball (complexify b) r, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
  intro w hw hord y hy
  have hU₀open : IsOpen U₀ := (C.coefficient true 0).domain_open
  have hb₀ : complexify b ∈ U₀ := (C.coefficient true 0).contains_germ
  have hg : AnalyticOnNhd ℂ (C.coefficient true 0).value U₀ := (C.coefficient true 0).analytic
  have hgerm := germ_complexIndependentJet (k := k) hU₀open hb₀ hg (C.coefficient true 0).coefficient_germ w hord
  have key : JointGrowth.wordSlotDerivative w ((C.tree.array true).coeff (exponentOfCoordinates m 0)) =
      ((JointGrowth.retainedWordPacket hm C D w).1.tree.array true).coeff (exponentOfCoordinates m 0) := by
    rw [exponentOfCoordinates_zero]
    exact (JointGrowth.retainedWordPacket_zero_coefficient hm C D positive true w).symm
  rw [key] at hgerm
  have hballU₀ : Metric.ball (complexify b) r ⊆ U₀ := hball.trans inter_subset_left
  have hballW : Metric.ball (complexify b) r ⊆
      ((JointGrowth.retainedWordPacket hm C D w).1.coefficient true 0).domain :=
    hball.trans (inter_subset_right.trans (Set.biInter_subset_of_mem (show w ∈ W from hw)))
  have heq := ordinaryCoefficient_eqOn_of_realGerm' ((JointGrowth.retainedWordPacket hm C D w).1.coefficient true 0)
    Metric.isOpen_ball (convex_ball (complexify b) r).isPreconnected (Metric.mem_ball_self hr) hballU₀ hballW
    (analyticOnNhd_complexIndependentJet hU₀open hg _) hgerm
  have hyU₀ : (fun l => y (Fin.castAdd k l)) ∈ U₀ := hballU₀ hy
  rw [complexIndependentJet_extension_eqOn hU₀open hg w hord hyU₀]
  exact (heq hy).symm

#print axioms complexIndependentJet_extension_eqOn
#print axioms germ_complexIndependentJet
#print axioms ordinaryCoefficient_eqOn_of_realGerm'
#print axioms retainedChain_zeroCoefficientJetsOn

end Hilbert16.CleanRoom
