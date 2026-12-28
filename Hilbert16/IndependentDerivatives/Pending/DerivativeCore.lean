import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Basic
import Hilbert16.IndependentDerivatives.DerivItemLists
import Hilbert16.IndependentDerivatives.Pending.BaseItemBudget
import Hilbert16.IndependentDerivatives.Pending.BaseItemNhds
import Hilbert16.IndependentDerivatives.Pending.DerivItemListsFacts
import Hilbert16.IndependentDerivatives.Pending.DerivItemListsOpen
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.TriangularAnalytic
import Hilbert16.Retest.FormalArray
/-!
# The core of an independent derivative

Source: 03-separation.tex:91–205; 04-calculus.tex:95–127,356–402.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
open Set Filter ContinuousLinearMap
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The band-zero root label is the packet root. -/
private theorem rootLabel_eq_packetRoot (hm : 0 < m) :
    rootLabel hm = PacketLabel.root m := by
  unfold rootLabel PacketLabel.root
  refine Sigma.ext ?_ ?_
  · exact Fin.ext rfl
  · apply heq_of_eq
    funext i
    exact Fin.elim0 i

private theorem tailRoot_raw (C : PacketCore Tag F n b) (D : PacketData C) (hm : 0 < m)
    (slot : ComplexDerivativeSlot (n + k))
    (T' : PacketTailCore C D ⟨0, hm⟩ 0
      (fun sign => liftedIndependentJet (C.raw sign (rootLabel hm)) [slot]))
    (sign : Bool) :
    T'.atlas.raw sign (PacketLabel.root m) =
      liftedIndependentJet (C.raw sign (PacketLabel.root m)) [slot] := by
  rw [← rootLabel_eq_packetRoot hm]
  exact T'.root_eq sign

private theorem complexIndependentJet_eventuallyEq {d : ℕ} {f g : ComplexSpace d → ℂ}
    {x : ComplexSpace d} (h : f =ᶠ[𝓝 x] g) (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word f =ᶠ[𝓝 x] complexIndependentJet word g := by
  induction word with
  | nil => simpa [complexIndependentJet] using h
  | cons s rest ih =>
      filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
      simp only [complexIndependentJet]
      rw [hy]

private theorem complexIndependentJet_eqOn {d : ℕ} {f g : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hfg : EqOn f g U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word f x = complexIndependentJet word g x :=
  (complexIndependentJet_eventuallyEq
      (by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact hfg hy)
      word).self_of_nhds

/-- The real-linear embedding of a real point into its complex coordinate. -/
private def realEmbedding (d : ℕ) : Space d →L[ℝ] ComplexSpace d :=
  pi fun j => (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (proj j)

private theorem realEmbedding_apply (d : ℕ) (t : Space d) :
    realEmbedding d t = fun j => (t j : ℂ) := by
  ext j
  rfl

private theorem realEmbedding_single {d : ℕ} (i : Fin d) :
    realEmbedding d (Pi.single i (1 : ℝ)) = Pi.single i (1 : ℂ) := by
  ext t
  by_cases ht : t = i
  · subst ht
    simp [realEmbedding, Complex.ofRealCLM_apply]
  · simp [realEmbedding, ht, Complex.ofRealCLM_apply]

private theorem central_real_eventuallyEq (C : PacketCore Tag F n b)
    {x : Space (n + k)} (hx : x ∈ C.realDomain) :
    (fun y => C.central.value (C.realCentral x hx).representative (fun j => (y j : ℂ))) =ᶠ[𝓝 x]
      C.realFunction := by
  let r := C.realCentral x hx
  obtain ⟨U, hUopen, hxU, hU⟩ := C.realLift_locally_fixed x hx
  have hcont : Continuous (fun y : Space (n + k) => fun j => (y j : ℂ)) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  have hpre : (fun y : Space (n + k) => fun j => (y j : ℂ)) ⁻¹'
      C.central.domain r.representative ∈ 𝓝 x :=
    hcont.tendsto x ((C.central.domain_open r.representative).mem_nhds r.contains)
  filter_upwards [hpre, hUopen.mem_nhds hxU] with y hyPre hyU
  have hy : y ∈ C.realDomain := (hU y hyU).1
  have hlift : C.realLift y = C.realLift x := (hU y hyU).2
  let s := C.realCentral y hy
  have htag : C.central.tag r.representative = C.central.tag s.representative := by
    rw [r.same_lift, s.same_lift, hlift]
  have hov := C.central.overlap r.representative s.representative htag ⟨hyPre, s.contains⟩
  have hid := C.realFunction_identity y hy
  unfold RepresentativeAt.value at hid
  rw [hov]
  exact hid

/-- Real directional derivative of a real-room value, multiplied by `I` on an imaginary slot. -/
private def realDirectionalDerivative {d : ℕ} (slot : ComplexDerivativeSlot d)
    (f : Space d → ℂ) : Space d → ℂ :=
  fun x => (if slot.2 then Complex.I else 1) * fderiv ℝ f x (Pi.single slot.1 (1 : ℝ))

private theorem boolIte_false {α : Type} (t e : α) : (if false then t else e) = e :=
  (Bool.cond_eq_ite false t e).symm.trans Bool.cond_false

private theorem boolIte_true {α : Type} (t e : α) : (if true then t else e) = t :=
  (Bool.cond_eq_ite true t e).symm.trans Bool.cond_true

private theorem realDirectionalDerivative_analytic {d : ℕ} {f : Space d → ℂ}
    {U : Set (Space d)} (slot : ComplexDerivativeSlot d) (hf : AnalyticOnNhd ℝ f U) :
    AnalyticOnNhd ℝ (realDirectionalDerivative slot f) U := by
  rcases slot with ⟨j, imag⟩
  let v : Space d := Pi.single j (1 : ℝ)
  have hdir : AnalyticOnNhd ℝ (fun x => fderiv ℝ f x v) U := by
    have hfun : (fun x => fderiv ℝ f x v) =
        (ContinuousLinearMap.apply ℝ ℂ v) ∘ fderiv ℝ f := by
      funext x
      rfl
    rw [hfun]
    exact (ContinuousLinearMap.apply ℝ ℂ v).comp_analyticOnNhd hf.fderiv
  cases imag with
  | false =>
      have hfun : realDirectionalDerivative (j, false) f = fun x => fderiv ℝ f x v := by
        funext x
        unfold realDirectionalDerivative
        rw [boolIte_false, one_mul]
      rw [hfun]
      exact hdir
  | true =>
      have hfun : realDirectionalDerivative (j, true) f =
          fun x => Complex.I * fderiv ℝ f x v := by
        funext x
        unfold realDirectionalDerivative
        rw [boolIte_true]
      rw [hfun]
      exact (analyticOnNhd_const (v := Complex.I)).mul hdir

private theorem slotCentral_real_eq (C : PacketCore Tag F n b)
    (slot : ComplexDerivativeSlot (n + k)) {x : Space (n + k)} (hx : x ∈ C.realDomain) :
    complexIndependentJet [slot]
        (C.central.value (C.realCentral x hx).representative) (fun j => (x j : ℂ)) =
      realDirectionalDerivative slot C.realFunction x := by
  rcases slot with ⟨j, imag⟩
  let r := C.realCentral x hx
  let f := C.central.value r.representative
  let emb := realEmbedding (n + k)
  have hembeq : ∀ y, emb y = fun t => (y t : ℂ) := realEmbedding_apply (n + k)
  have hcast : (fun y => f (fun t => (y t : ℂ))) =ᶠ[𝓝 x] C.realFunction :=
    central_real_eventuallyEq C hx
  have hsame : (fun y => f (emb y)) =ᶠ[𝓝 x] fun y => f (fun t => (y t : ℂ)) := by
    filter_upwards with y
    rw [hembeq y]
  have hnear := hsame.trans hcast
  have hxemb : emb x ∈ C.central.domain r.representative := by
    rw [hembeq x]
    exact r.contains
  have hdiff : DifferentiableAt ℝ f (emb x) :=
    ((C.central.smooth r.representative).contDiffAt
      ((C.central.domain_open r.representative).mem_nhds hxemb)).differentiableAt (by decide)
  have hreal : fderiv ℝ f (fun t => (x t : ℂ)) (Pi.single j (1 : ℂ)) =
      fderiv ℝ C.realFunction x (Pi.single j (1 : ℝ)) := by
    have hsingle : emb (Pi.single j (1 : ℝ)) = Pi.single j (1 : ℂ) := realEmbedding_single j
    have hchain := (hdiff.hasFDerivAt.comp x emb.hasFDerivAt).fderiv
    have hcomp : (fun y => f (emb y)) = f ∘ emb := rfl
    have hmove : fderiv ℝ f (emb x) (Pi.single j (1 : ℂ)) =
        fderiv ℝ (f ∘ emb) x (Pi.single j (1 : ℝ)) := by
      rw [← hsingle, hchain, ContinuousLinearMap.comp_apply]
    rw [hembeq x] at hmove
    rw [hmove, ← hcomp, hnear.fderiv_eq]
  cases imag with
  | false =>
      simp only [complexIndependentJet, realDirectionalDerivative]
      rw [boolIte_false, hreal, one_mul]
  | true =>
      have hAn : AnalyticAt ℂ f (fun t => (x t : ℂ)) :=
        C.central_holomorphic r.representative _ r.contains
      have hI : fderiv ℝ f (fun t => (x t : ℂ)) (Pi.single j Complex.I) =
          Complex.I * fderiv ℝ f (fun t => (x t : ℂ)) (Pi.single j (1 : ℂ)) := by
        have hzero := analyticAt_inputDefect_zero hAn j
        simp only [inputDefect, complexIndependentJet] at hzero
        rw [ite_true, boolIte_false] at hzero
        exact sub_eq_zero.mp hzero
      simp only [complexIndependentJet, realDirectionalDerivative]
      rw [ite_true, hI, hreal]

/-- The packet core of a differentiated root tail on its fitted item domains. -/
def derivativeTailCore (C : PacketCore Tag F n b) (D : PacketData C) (hm : 0 < m)
    (slot : ComplexDerivativeSlot (n + k))
    (T' : PacketTailCore C D ⟨0, hm⟩ 0
      (fun sign => liftedIndependentJet (C.raw sign (rootLabel hm)) [slot]))
    (X : ItemDomainLists m n b) :
    PacketCore Tag F n b where
  tree := T'.atlas.tree
  raw := T'.atlas.raw
  raw_independent := T'.atlas.raw_independent
  central := liftedIndependentJet C.central [slot]
  central_holomorphic := fun r => by
    simpa [liftedIndependentJet] using
      analyticOnNhd_complexIndependentJet (C.central.domain_open r)
        (C.central_holomorphic r) [slot]
  root_coverage := fun sign r x hx => by
    have hraw := tailRoot_raw C D hm slot T' sign
    revert r hx
    rw [hraw]
    intro r hx
    obtain ⟨s⟩ := C.root_coverage sign r x hx
    exact ⟨jetRepresentativeAt s [slot]⟩
  root_identity := fun sign lift x r s => by
    have hraw := tailRoot_raw C D hm slot T' sign
    revert r
    rw [hraw]
    intro r
    have hEq : EqOn ((C.raw sign (PacketLabel.root m)).value r.representative)
        (C.central.value s.representative)
        ((C.raw sign (PacketLabel.root m)).domain r.representative ∩
          C.central.domain s.representative) := by
      intro y hy
      exact C.root_identity sign lift y
        ⟨r.representative, hy.1, r.same_lift⟩ ⟨s.representative, hy.2, s.same_lift⟩
    have hopen : IsOpen ((C.raw sign (PacketLabel.root m)).domain r.representative ∩
        C.central.domain s.representative) :=
      ((C.raw sign (PacketLabel.root m)).domain_open r.representative).inter
        (C.central.domain_open s.representative)
    have hjet := complexIndependentJet_eqOn hopen hEq [slot] ⟨r.contains, s.contains⟩
    simpa [RepresentativeAt.value, liftedIndependentJet] using hjet
  coefficient := T'.atlas.coefficient
  terminal_identity := T'.atlas.terminal_identity
  absent_raw := T'.atlas.absent_raw
  PrimitiveLift := Tag
  primitiveLift := id
  backgroundAtlas := C.backgroundAtlas
  background_positive := C.background_positive
  background_nonnegative_children := C.background_nonnegative_children
  background := C.background
  background_raw_identity := C.background_raw_identity
  background_independent := C.background_independent
  logarithm := C.logarithm
  flag_identity := C.flag_identity
  firstBand := C.firstBand
  firstBand_zero := C.firstBand_zero
  realDomain := C.realDomain
  realDomain_open := C.realDomain_open
  ordinaryDomain := C.ordinaryDomain
  ordinaryDomain_open := C.ordinaryDomain_open
  ordinary_contains := C.ordinary_contains
  freeDomain := C.freeDomain
  freeDomain_open := C.freeDomain_open
  real_domain_product := C.real_domain_product
  realLift := C.realLift
  realLift_locally_fixed := C.realLift_locally_fixed
  realCentral := fun x hx => jetRepresentativeAt (C.realCentral x hx) [slot]
  realRawRoot := fun sign x hx => by
    have hraw := tailRoot_raw C D hm slot T' sign
    rw [hraw]
    obtain ⟨s⟩ := C.realRawRoot sign x hx
    exact ⟨jetRepresentativeAt s [slot]⟩
  realFunction := realDirectionalDerivative slot C.realFunction
  realFunction_analytic := realDirectionalDerivative_analytic slot C.realFunction_analytic
  realFunction_identity := fun x hx => by
    simpa [RepresentativeAt.value, liftedIndependentJet, jetRepresentativeAt] using
      slotCentral_real_eq C slot hx
  realLogarithm := C.realLogarithm
  realBackground := C.realBackground
  realScaleFunction := C.realScaleFunction
  realScale_analytic := C.realScale_analytic
  realScale_identity := C.realScale_identity
  realBackgroundFunction := C.realBackgroundFunction
  realBackground_analytic := C.realBackground_analytic
  realBackground_identity := C.realBackground_identity
  real_logarithm_values := C.real_logarithm_values
  real_background_values := C.real_background_values
  real_background_bounded := C.real_background_bounded
  Cutoff := C.Cutoff
  cutoff := C.cutoff
  cutoff_real := C.cutoff_real
  transitionDomains := derivTransitionLists C X T'.atlas.tree
  labelDomains := derivLabelLists C X
  useDomains := derivUseLists C X
  transitionDomains_nhds := (derivItemLists_nhds C X T'.atlas.tree).1
  labelDomains_nhds := derivLabelLists_nhds C X
  useDomains_nhds := (derivItemLists_nhds C X T'.atlas.tree).2
  transitionDomains_open := (derivItemLists_open C X T'.atlas.tree).1
  labelDomains_open := derivLabelLists_open C X
  useDomains_open := (derivItemLists_open C X T'.atlas.tree).2
  transitionDomains_budget := derivTransitionLists_budget C X T'.atlas.tree

/- Proof sketch. `toPacketAtlas := { T'.atlas with central := liftedIndependentJet C.central [slot] }`:
`central_holomorphic` (a real directional derivative of a holomorphic function is holomorphic;
an imaginary slot is `I` times the real one, `fderiv_real_direction_analyticOnNhd`,
PacketDesign/DerivativeCore.lean:158); `root_coverage` and `root_identity` from `C`'s through
`T'.root_eq` at `rootLabel hm = PacketLabel.root m` (`Fin.ext`, `funext` on `Fin 0`), the jets of
representatives agreeing on the open intersection of domains (`complexIndependentJet_eqOn`).
The primitive lift is the identity of the tags (so injective). Every other `PacketCore`
field is `C`'s (backgrounds, logarithms, flag identity, first band, domains, real lift, real
logarithm/background data, cutoffs), as in
`derivativePacketCore` (PacketDesign/DerivativeCore.lean:605). Real fields: `realCentral`/
`realRawRoot` are jet representatives of `C`'s (`jetRepresentativeAt`); `realFunction` is
`(if slot.2 then I else 1) •` the real directional derivative of `C.realFunction` along
`slot.1` (`complexRealJet`), analytic, with `realFunction_identity` from
`coreDerivativeReal_eventuallyEq` and holomorphy for the imaginary slot. The last conjunct:
`W := core.central.domain r`, `r' := r`. -/
/-- The derivative core of a derivative tail of the packet: the atlas of the
derivative tail with the slot jet of the central function (holomorphic, covering and
identifying the differentiated root), the identity of the tags as its primitive lift, the
packet's backgrounds, logarithms, cutoffs and real background data, and on the real room
the slot jet of the
real function (`I` times the real directional derivative for an imaginary slot, by
holomorphy of the central function), and as item lists the base lists of `X`, closed under the source plan
(`derivTransitionLists`, `derivLabelLists`, `derivUseLists`: the domains its evaluation through the packet
uses item by item, with the items its source plan generates from each). Source: 03-separation.tex:91–100;
04-calculus.tex:95–127,356–402. -/
theorem derivativeCore_exists_captured (C : PacketCore Tag F n b) (D : PacketData C) (hm : 0 < m)
    (slot : ComplexDerivativeSlot (n + k))
    (T' : PacketTailCore C D ⟨0, hm⟩ 0
      (fun sign => liftedIndependentJet (C.raw sign (rootLabel hm)) [slot]))
    (X : ItemDomainLists m n b) :
    ∃ core : PacketCore Tag F n b,
      core = derivativeTailCore C D hm slot T' X ∧
      core.tree = T'.atlas.tree ∧ core.raw = T'.atlas.raw ∧
      core.backgroundAtlas = C.backgroundAtlas ∧ core.background = C.background ∧
      core.logarithm = C.logarithm ∧ core.realLift = C.realLift ∧
      core.realDomain = C.realDomain ∧ core.freeDomain = C.freeDomain ∧
      core.firstBand = C.firstBand ∧ core.Cutoff = C.Cutoff ∧ HEq core.cutoff C.cutoff ∧
      Function.Injective core.primitiveLift ∧
      (∀ t, core.transitionDomains t = derivTransitionLists C X T'.atlas.tree t) ∧
      (∀ x, core.labelDomains x = derivLabelLists C X x) ∧
      (∀ u, core.useDomains u = derivUseLists C X u) ∧
      ∀ r x, x ∈ core.central.domain r →
        ∃ (W : Set (ComplexSpace (n + k))) (r' : C.central.Representative),
          IsOpen W ∧ x ∈ W ∧ W ⊆ core.central.domain r ∧
          C.central.tag r' = core.central.tag r ∧ W ⊆ C.central.domain r' ∧
          Set.EqOn (core.central.value r)
            (complexIndependentJet [slot] (C.central.value r')) W := by
  refine ⟨derivativeTailCore C D hm slot T' X, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    HEq.rfl, fun _ _ h => h, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  intro r x hx
  exact ⟨(derivativeTailCore C D hm slot T' X).central.domain r, r,
    (derivativeTailCore C D hm slot T' X).central.domain_open r, hx, subset_rfl, rfl, subset_rfl,
    fun _ _ => rfl⟩


/-- Existence of the derivative core with its geometric and numerical clauses. -/
theorem derivativeCore_exists (C : PacketCore Tag F n b) (D : PacketData C) (hm : 0 < m)
    (slot : ComplexDerivativeSlot (n + k))
    (T' : PacketTailCore C D ⟨0, hm⟩ 0
      (fun sign => liftedIndependentJet (C.raw sign (rootLabel hm)) [slot]))
    (X : ItemDomainLists m n b) :
    ∃ core : PacketCore Tag F n b,
      core.tree = T'.atlas.tree ∧ core.raw = T'.atlas.raw ∧
      core.backgroundAtlas = C.backgroundAtlas ∧ core.background = C.background ∧
      core.logarithm = C.logarithm ∧ core.realLift = C.realLift ∧
      core.realDomain = C.realDomain ∧ core.freeDomain = C.freeDomain ∧
      core.firstBand = C.firstBand ∧ core.Cutoff = C.Cutoff ∧ HEq core.cutoff C.cutoff ∧
      Function.Injective core.primitiveLift ∧
      (∀ t, core.transitionDomains t = derivTransitionLists C X T'.atlas.tree t) ∧
      (∀ x, core.labelDomains x = derivLabelLists C X x) ∧
      (∀ u, core.useDomains u = derivUseLists C X u) ∧
      ∀ r x, x ∈ core.central.domain r →
        ∃ (W : Set (ComplexSpace (n + k))) (r' : C.central.Representative),
          IsOpen W ∧ x ∈ W ∧ W ⊆ core.central.domain r ∧
          C.central.tag r' = core.central.tag r ∧ W ⊆ C.central.domain r' ∧
          Set.EqOn (core.central.value r)
            (complexIndependentJet [slot] (C.central.value r')) W := by
  obtain ⟨core, -, hcore⟩ := derivativeCore_exists_captured C D hm slot T' X
  exact ⟨core, hcore⟩

end Hilbert16.IndependentDerivatives
