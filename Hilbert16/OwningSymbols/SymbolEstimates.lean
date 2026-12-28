import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AffineSourceJets
import Hilbert16.Blueprint.FlagCalculus.BackstepRequests
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourceDefects
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RetainedSourceProduct
import Hilbert16.Blueprint.Pending.TailSourceMultipliers
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.DisplayedPointGrowth
import Hilbert16.ExponentialMonomial.ExpLinear
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.ExponentialMonomial.Pending.AmbientSourceExponential
import Hilbert16.ExponentialMonomial.Pending.ExpJetFormShape
import Hilbert16.ExponentialMonomial.Pending.ExponentialSourceFormSpec
import Hilbert16.ExponentialMonomial.Pending.LiftedSourceRepresentative
import Hilbert16.ExponentialMonomial.Pending.RetainedFactorNumericalThreshold
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.ScaleJets
import Hilbert16.ExponentialMonomial.SourceJetForms
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorRoomPoint
import Hilbert16.ExponentialMonomial.TaylorSourceGerms
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.Pending.OpenSymbolDemandFloor
import Hilbert16.OwningSymbols.Pending.SymbolDemandFloor
import Hilbert16.OwningSymbols.Pending.SymbolDemandItemFits
import Hilbert16.OwningSymbols.Pending.SymbolDemandMono
import Hilbert16.OwningSymbols.Pending.SymbolDemandShape
import Hilbert16.OwningSymbols.Pending.SymbolDemandSpec
import Hilbert16.OwningSymbols.Pending.SymbolEvalWeaken
import Hilbert16.OwningSymbols.Pending.SymbolEvaluation
import Hilbert16.OwningSymbols.Pending.WordBoundShape
import Hilbert16.OwningSymbols.SymbolApprox
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.SymbolJets
import Hilbert16.OwningSymbols.SymbolSourceOrigins
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.AmbientJetProducts
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.TriangularAnalytic
/-!
# Band estimates of a dependent owning symbol

The band estimates of a grafted atlas of the owning symbol at band `i` consist of
the demand bookkeeping, the evaluation on the band demand, request-level growth,
label bounds and the band-`i` transitions. The label bounds are formula
estimates of `D log W_i = -D Z_{i,i}`: triangular jets of the current scales
through the background jets and the geometry, and source pullbacks of the
defects of the logarithms. The transitions compare the actual symbol with the
partial sums of its band series: the differentiated background transitions,
taken one budget deeper, give `X (1 - B_i) = A_i` up to their remainders, and
finite geometric and exponential remainders and coefficient growth, paid by the
side weight, give the remainder bound.
Source: 03-separation.tex:91–205; 04-calculus.tex:101–158,315–390,403–489.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)
  (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ slot' : ComplexDerivativeSlot (n + k),
    SymbolTail C D q slot')
  (hsource : LaterSlotSources C D i hi slot σ)

/-- The chosen evaluation of a grafted symbol atlas on the band demand. -/
def symbolEval (BA : BandAtlas (symbolBandData C D i hi slot σ hsource)) (R : PacketRequest m n k b)
    (hR : PrefixTailRequest i 0 R) (W : PacketRequest m n k b)
    (hW : (symbolDemand C i hi R).Refines W) (T : PacketTest F n b W)
    (E : PacketEvaluation C T) : TailEvalOn (bandPart i 0 R) BA.atlas E :=
  (symbolEvaluation_exists C D i hi slot σ hsource BA R hR W hW T E).choose.restrict
    (bandPart_labels_symbolDemand C i hi R) (bandPart_uses_symbolDemand C i hi R) le_rfl

theorem symbolEval_spec (BA : BandAtlas (symbolBandData C D i hi slot σ hsource))
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i 0 R) (W : PacketRequest m n k b)
    (hW : (symbolDemand C i hi R).Refines W) (T : PacketTest F n b W)
    (E : PacketEvaluation C T) :
    (∀ sign, (symbolEval C D i hi slot σ hsource BA R hR W hW T E).domain sign ⟨i.castSucc, 0⟩ =
      (T.geometry.room sign i).domain) ∧
    (∀ sign word, ((symbolEval C D i hi slot σ hsource BA R hR W hW T E).raw sign
      ⟨i.castSucc, 0⟩).jet word = (owningDerivativeEvaluation E sign i slot).jet word) ∧
    ∀ sign α, α ≠ ⟨i.castSucc, 0⟩ → ∀ word z,
      ((symbolEval C D i hi slot σ hsource BA R hR W hW T E).raw sign α).jet word z = 0 :=
  ⟨(symbolEvaluation_exists C D i hi slot σ hsource BA R hR W hW T E).choose_spec.1,
    (symbolEvaluation_exists C D i hi slot σ hsource BA R hR W hW T E).choose_spec.2.1,
    (symbolEvaluation_exists C D i hi slot σ hsource BA R hR W hW T E).choose_spec.2.2.1⟩

/-- The selected band covers every actual symbol occurrence.
Source: 04-calculus.tex:95–109,141–158,356–402. -/
theorem symbolEval_covers (BA : BandAtlas (symbolBandData C D i hi slot σ hsource))
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i 0 R) (W : PacketRequest m n k b)
    (hW : (symbolDemand C i hi R).Refines W) (T : PacketTest F n b W)
    (E : PacketEvaluation C T) {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (used : T.MainDemandAt (bandPart i 0 R) sign α z) :
    z ∈ (symbolEval C D i hi slot σ hsource BA R hR W hW T E).domain sign α :=
  bandPart_domain (T := T)
    (symbolEval_spec C D i hi slot σ hsource BA R hR W hW T E).1
    (symbolEvaluation_exists C D i hi slot σ hsource BA R hR W hW T E).choose_spec.2.2.2.1 used

open Hilbert16.ExponentialMonomial in
/-- Request-level growth of the owning symbol: on the band at or below its side,
`D Z_{i,i}` is a finite sum of products of current scales `Z_{l,i}` (`l ≥ i`),
background jets and coordinate derivatives (triangular differentiation of the
flag identities), so its logarithmic size is a fixed multiple of the scale, with
the entering term from the background growth.
Source: 03-separation.tex:93–103; 04-calculus.tex:288–304,356–390. -/
theorem symbolGrowth_exists (hdep : i ∉ Set.range F.freeNode) :
    ∃ growth : PacketRequest m n k b → ℝ → ℝ,
      (∀ (L : PacketRequest m n k b) (W K : ℝ), growth (L.raiseSideWeight W) K = growth L K) ∧
      (∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' → ∀ K, growth L K = growth L' K) ∧
      ∀ (BA : BandAtlas (symbolBandData C D i hi slot σ hsource)) (R : PacketRequest m n k b)
        (hR : PrefixTailRequest i 0 R) (W : PacketRequest m n k b)
        (hW : (symbolDemand C i hi R).Refines W)
        (ι : Type) (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
        (L : PacketRequest m n k b) (hL : PrefixTailRequest i 0 L) (K : ℝ),
        L.GrowthExtension R → PacketLabelGrowth A E (symbolDemand C i hi L) K →
          TailLabelGrowth L (bandPart i 0 R) BA.atlas A
            (fun a => symbolEval C D i hi slot σ hsource BA R hR W hW (A.test a) (E a)) (growth L K) := by
  refine ⟨fun L K => symbolJetConst F (wordBound L) *
    (Real.log (scaleJetConst F (wordBound L + 1)) + 2 * |K| + 3), fun _ _ _ => rfl,
    fun L L' h K => by simp only [wordBound_sameShape h], ?_⟩
  intro BA R hR W hW ι A E L hL K hLR hK
  have orig (a : ι) := (A.test a).ownerRegion_onTail_subset
    (symbolEval C D i hi slot σ hsource BA R hR W hW (A.test a) (E a)).room
  have back : R.backstep ≤ W.backstep := hW.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨H₀, hH₀, hg⟩ := hK
  have hc1 := symbolJetConst_one_le F (wordBound L)
  have hκ0 : 0 ≤ Real.log (scaleJetConst F (wordBound L + 1)) :=
    Real.log_nonneg (one_le_scaleJetConst F _)
  have hK0 : 0 ≤ |K| := abs_nonneg K
  -- the background labels of band `i` are requested by the symbol demand
  have hreq : ∀ sign l, RequestedBackgroundLabel (symbolDemand C i hi L) sign i 0 l :=
    fun sign l => ⟨_, symbolRootBackground C i hi L sign l, rfl, rfl, rfl, Or.inl rfl⟩
  have hwords : ∀ word ∈ L.derivatives, ∀ v, v.Sublist (word ++ [slot]) →
      v ∈ (symbolDemand C i hi L).derivatives := by
    intro word hw v hv
    have h1 : word.length ≤ wordBound L := Finset.le_sup (f := List.length) hw
    have h2 := hv.length_le
    simp only [List.length_append, List.length_singleton] at h2
    exact mem_jetWords.mpr (by omega)
  have hlen : ∀ word ∈ L.derivatives, word.length ≤ wordBound L :=
    fun word hw => Finset.le_sup (f := List.length) hw
  have hzero : logPlusNorm (0 : ℂ) = 0 := by
    unfold logPlusNorm
    simp
  refine ⟨⟨(displayedGrowthThreshold A).comparisons ++ H₀.comparisons⟩, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact displayedGrowthThreshold_expressions A e he
    · exact hH₀ e he
  · intro a sign j α word hw z point
    have hz := orig a sign j .band point.1.1
    have hr := point.1.2.2
    have hr₁ : (displayedGrowthThreshold A).Ready (A.test a).path z.re :=
      fun e he => hr e (List.mem_append_left _ he)
    have hr₂ : H₀.Ready (A.test a).path z.re := fun e he => hr e (List.mem_append_right _ he)
    have spec := symbolEval_spec C D i hi slot σ hsource BA R hR W hW (A.test a) (E a)
    have hY1 := (displayedGrowth_point A a hz hr₁).1
    have he0 := enteringExceptional_nonneg' (A.test a).path j
    by_cases hlab : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨i.castSucc, 0⟩
    · have hj : j = i := Fin.castSucc_injective _ (congrArg Sigma.fst hlab)
      subst hj
      rw [hlab, congrFun (spec.2.1 sign word) z]
      set Y := (((A.test a).geometry.determination sign j).scale j z).re
      set e := (A.test a).path.enteringExceptional j
      have hG : 0 ≤ |K| * Y + |K| * e := by positivity
      have hb := owningSymbol_logPlusNorm_le A E a sign j slot word (wordBound L) (hlen word hw)
        hz hr₁ hG (fun l v hv => by
          have h := hg.background_raw_growth a sign j 0 l (hreq sign l) v (hwords word hw v hv)
            z hz ⟨(sub_le_sub_left back _).trans point.1.2.1, hr₂⟩ (symbolRootBackground_used C j hi L (A.test a) sign l hz)
          have h1 : K * Y ≤ |K| * Y := mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)
          have h2 : K * e ≤ |K| * e := mul_le_mul_of_nonneg_right (le_abs_self K) he0
          linarith)
      refine hb.trans ?_
      have hinner : Real.log (scaleJetConst F (wordBound L + 1)) + (|K| * Y + |K| * e) + Y + 1 ≤
          (Real.log (scaleJetConst F (wordBound L + 1)) + 2 * |K| + 3) * Y +
            (Real.log (scaleJetConst F (wordBound L + 1)) + 2 * |K| + 3) * e := by
        have h1 : Real.log (scaleJetConst F (wordBound L + 1)) ≤
            Real.log (scaleJetConst F (wordBound L + 1)) * Y := le_mul_of_one_le_right hκ0 hY1
        have h2 : 0 ≤ (Real.log (scaleJetConst F (wordBound L + 1)) + |K| + 3) * e := by
          positivity
        nlinarith
      calc _ ≤ symbolJetConst F (wordBound L) *
            ((Real.log (scaleJetConst F (wordBound L + 1)) + 2 * |K| + 3) * Y +
              (Real.log (scaleJetConst F (wordBound L + 1)) + 2 * |K| + 3) * e) :=
            mul_le_mul_of_nonneg_left hinner (by linarith)
        _ = _ := by ring
    · rw [spec.2.2 sign _ hlab word z, hzero]
      have : 0 ≤ symbolJetConst F (wordBound L) *
          (Real.log (scaleJetConst F (wordBound L + 1)) + 2 * |K| + 3) := by positivity
      positivity
  · intro a sign j α word hw z point _used
    have hz := orig a sign j .fringe point.1
    have hr := point.2.2
    have hzb := BandRoom.fringe_subset_belowSide _ hz
    have hr₁ : (displayedGrowthThreshold A).Ready (A.test a).path z.re :=
      fun e he => hr e (List.mem_append_left _ he)
    have hr₂ : H₀.Ready (A.test a).path z.re := fun e he => hr e (List.mem_append_right _ he)
    have spec := symbolEval_spec C D i hi slot σ hsource BA R hR W hW (A.test a) (E a)
    have hY1 := (displayedGrowth_point A a hzb hr₁).1
    by_cases hlab : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨i.castSucc, 0⟩
    · have hj : j = i := Fin.castSucc_injective _ (congrArg Sigma.fst hlab)
      subst hj
      rw [hlab, congrFun (spec.2.1 sign word) z]
      set Y := (((A.test a).geometry.determination sign j).scale j z).re
      have hG : 0 ≤ |K| * Y := by positivity
      have hb := owningSymbol_logPlusNorm_le A E a sign j slot word (wordBound L) (hlen word hw)
        hzb hr₁ hG (fun l v hv => by
          have h := hg.background_raw_side a sign j 0 l (hreq sign l) v (hwords word hw v hv)
            z hz ⟨(sub_le_sub_left back _).trans point.2.1, hr₂⟩ (symbolRootBackground_used C j hi L (A.test a) sign l hzb)
          have h1 : K * Y ≤ |K| * Y := mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)
          linarith)
      refine hb.trans ?_
      have hinner : Real.log (scaleJetConst F (wordBound L + 1)) + |K| * Y + Y + 1 ≤
          (Real.log (scaleJetConst F (wordBound L + 1)) + 2 * |K| + 3) * Y := by
        have h1 : Real.log (scaleJetConst F (wordBound L + 1)) ≤
            Real.log (scaleJetConst F (wordBound L + 1)) * Y := le_mul_of_one_le_right hκ0 hY1
        nlinarith
      calc _ ≤ symbolJetConst F (wordBound L) *
            ((Real.log (scaleJetConst F (wordBound L + 1)) + 2 * |K| + 3) * Y) :=
            mul_le_mul_of_nonneg_left hinner (by linarith)
        _ = _ := by ring
    · rw [spec.2.2 sign _ hlab word z, hzero]
      have : 0 ≤ symbolJetConst F (wordBound L) *
          (Real.log (scaleJetConst F (wordBound L + 1)) + 2 * |K| + 3) := by positivity
      positivity

private theorem liftedDefect_congr_sym {g₁ g₂ : LiftedFunction Tag (n + k)} {D₁ D₂ : Set ℂ}
    {input : ℂ → ComplexSpace (n + k)} {L₁ : LiftedEvaluation g₁ D₁ input}
    {L₂ : LiftedEvaluation g₂ D₂ input} (hjet : ∀ w z, L₁.jet w z = L₂.jet w z)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k)) (z : ℂ) :
    liftedDefect L₁ word direction z = liftedDefect L₂ word direction z := by
  have h : L₁.jet = L₂.jet := funext fun w => funext fun z => hjet w z
  cases direction <;> simp only [liftedDefect, h]

private theorem liftedDefect_zeroJet_sym {g : LiftedFunction Tag (n + k)} {D : Set ℂ}
    {input : ℂ → ComplexSpace (n + k)} (L : LiftedEvaluation g D input)
    (hjet : ∀ w z, L.jet w z = 0) (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (z : ℂ) : liftedDefect L word direction z = 0 := by
  have h : L.jet = fun _ _ => 0 := funext fun w => funext fun z => hjet w z
  have hw : L.jet word = fun _ => 0 := funext fun z => hjet word z
  cases direction with
  | independent j => simp only [liftedDefect, h]; simp
  | path => simp only [liftedDefect, hw]; simp

private theorem bandRoom_domain_open {sign : Bool} (B : BandRoom sign) : IsOpen B.domain := by
  have hre : Continuous fun z : ℂ => z.re := Complex.continuous_re
  have hsh : Continuous fun z : ℂ => signedHeight sign z :=
    continuous_const.mul Complex.continuous_im
  exact (isOpen_lt continuous_const hre).inter
    ((isOpen_lt (B.continuous_lower.comp hre) hsh).inter
      (isOpen_lt hsh (B.continuous_upper.comp hre)))

private theorem input_differentiableAt_room {W : PacketRequest m n k b}
    (T : PacketTest F n b W) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) :
    DifferentiableAt ℝ T.input z :=
  ((PacketTest.input_analyticAt T (T.room_ordinary_range hz).1
    (T.geometry.path_domain sign j hz)).differentiableAt).restrictScalars ℝ

open Hilbert16.ExponentialMonomial Filter in
open scoped Topology in
private theorem ambientSourceDefect_congr_nhds {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (vIm vRe : V) (inp : V → ComplexSpace d) (x : V)
    (hx : inp x ∈ U) (hinput : DifferentiableAt ℝ inp x)
    (heq : Set.EqOn f g U) (w : List (ComplexDerivativeSlot d)) :
    ambientSourceDefect vIm vRe inp x f w = ambientSourceDefect vIm vRe inp x g w := by
  have hnear : f =ᶠ[𝓝 (inp x)] g := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact heq hy
  have hjet : complexIndependentJet w f =ᶠ[𝓝 (inp x)] complexIndependentJet w g :=
    complexIndependentJet_eventuallyEq hnear w
  have hcomp : (fun y => complexIndependentJet w f (inp y)) =ᶠ[𝓝 x]
      (fun y => complexIndependentJet w g (inp y)) :=
    hinput.continuousAt.eventually hjet
  simp only [ambientSourceDefect, hcomp.fderiv_eq]

open Hilbert16.ExponentialMonomial in
private theorem ambientSourceDefect_neg {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (vIm vRe : V) (inp : V → ComplexSpace d) (x : V)
    (f : ComplexSpace d → ℂ) (w : List (ComplexDerivativeSlot d)) :
    ambientSourceDefect vIm vRe inp x (fun y => -f y) w =
      -ambientSourceDefect vIm vRe inp x f w := by
  have hfun : (fun y => complexIndependentJet w (fun z => -f z) (inp y)) =
      -(fun y => complexIndependentJet w f (inp y)) := by
    funext y
    exact congrFun (complexIndependentJet_neg' w f) (inp y)
  unfold ambientSourceDefect
  rw [hfun, fderiv_neg]
  simp only [neg_apply]
  ring

open Hilbert16.ExponentialMonomial in
private theorem ambientSourceDefect_append {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (vIm vRe : V) (inp : V → ComplexSpace d) (x : V)
    (f : ComplexSpace d → ℂ) (w₁ w₂ : List (ComplexDerivativeSlot d)) :
    ambientSourceDefect vIm vRe inp x (complexIndependentJet w₂ f) w₁ =
      ambientSourceDefect vIm vRe inp x f (w₁ ++ w₂) := by
  have hfun : (fun y => complexIndependentJet w₁ (complexIndependentJet w₂ f) (inp y)) =
      fun y => complexIndependentJet (w₁ ++ w₂) f (inp y) := by
    funext y
    exact complexIndependentJet_append' w₁ w₂ f (inp y)
  unfold ambientSourceDefect
  rw [hfun]

open Hilbert16.ExponentialMonomial in
private theorem ambientSourceDefect_zero {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (vIm vRe : V) (inp : V → ComplexSpace d) (x : V)
    (w : List (ComplexDerivativeSlot d)) :
    ambientSourceDefect vIm vRe inp x (fun _ => 0) w = 0 := by
  have hfun : (fun y => complexIndependentJet w (fun _ : ComplexSpace d => (0 : ℂ)) (inp y)) =
      fun _ => (0 : ℂ) := by
    funext y
    exact congrFun (independentJet_zero w) (inp y)
  unfold ambientSourceDefect
  rw [hfun]
  simp

open Hilbert16.ExponentialMonomial Filter in
open scoped Topology in
private theorem ambientSourceDefect_add {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (vIm vRe : V) (inp : V → ComplexSpace d) (x : V)
    (hx : inp x ∈ U) (hinput : DifferentiableAt ℝ inp x)
    (w : List (ComplexDerivativeSlot d)) :
    ambientSourceDefect vIm vRe inp x (fun y => f y + g y) w =
      ambientSourceDefect vIm vRe inp x f w + ambientSourceDefect vIm vRe inp x g w := by
  have hnear : (fun y => complexIndependentJet w (fun z => f z + g z) (inp y)) =ᶠ[𝓝 x]
      fun y => complexIndependentJet w f (inp y) + complexIndependentJet w g (inp y) := by
    filter_upwards [hinput.continuousAt.eventually (hU.mem_nhds hx)] with y hy
    exact independentJet_add hU hf hg w hy
  have hdf : DifferentiableAt ℝ (fun y => complexIndependentJet w f (inp y)) x :=
    (((independentJet_smooth hU hf w).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)).comp x hinput
  have hdg : DifferentiableAt ℝ (fun y => complexIndependentJet w g (inp y)) x :=
    (((independentJet_smooth hU hg w).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)).comp x hinput
  unfold ambientSourceDefect
  rw [hnear.fderiv_eq, fderiv_fun_add hdf hdg]
  simp only [add_apply]
  ring

open Hilbert16.ExponentialMonomial Filter in
open scoped Topology in
private theorem ambientSourceDefect_const_mul {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (c : ℂ)
    (vIm vRe : V) (inp : V → ComplexSpace d) (x : V)
    (hx : inp x ∈ U) (hinput : DifferentiableAt ℝ inp x)
    (w : List (ComplexDerivativeSlot d)) :
    ambientSourceDefect vIm vRe inp x (fun y => c * f y) w =
      c * ambientSourceDefect vIm vRe inp x f w := by
  have hnear : (fun y => complexIndependentJet w (fun z => c * f z) (inp y)) =ᶠ[𝓝 x]
      fun y => c * complexIndependentJet w f (inp y) := by
    filter_upwards [hinput.continuousAt.eventually (hU.mem_nhds hx)] with y hy
    exact independentJet_const_mul hU hf c w hy
  have hdf : DifferentiableAt ℝ (fun y => complexIndependentJet w f (inp y)) x :=
    (((independentJet_smooth hU hf w).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)).comp x hinput
  unfold ambientSourceDefect
  rw [hnear.fderiv_eq, fderiv_const_mul hdf c]
  simp only [smul_apply, smul_eq_mul]
  ring

open Hilbert16.ExponentialMonomial in
private theorem ambientSourceDefect_finset_sum {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} (s : Finset ι) {A : ι → ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hA : ∀ q ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (A q) U)
    (vIm vRe : V) (inp : V → ComplexSpace d) (x : V)
    (hx : inp x ∈ U) (hinput : DifferentiableAt ℝ inp x)
    (w : List (ComplexDerivativeSlot d)) :
    ambientSourceDefect vIm vRe inp x (fun y => ∑ q ∈ s, A q y) w =
      ∑ q ∈ s, ambientSourceDefect vIm vRe inp x (A q) w := by
  classical
  revert hA
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty]
    exact ambientSourceDefect_zero vIm vRe inp x w
  | insert a s ha ih =>
    intro hA
    have hAa : ContDiffOn ℝ (⊤ : ℕ∞) (A a) U := hA a (Finset.mem_insert_self a s)
    have hAs : ∀ q ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (A q) U :=
      fun q hq => hA q (Finset.mem_insert_of_mem hq)
    have hfun : (fun y => ∑ q ∈ insert a s, A q y) =
        fun y => A a y + ∑ q ∈ s, A q y := by
      funext y
      rw [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha,
      ambientSourceDefect_add hU hAa (ContDiffOn.sum hAs) vIm vRe inp x hx hinput w,
      ih hAs]

open Hilbert16.ExponentialMonomial in
private theorem evaluatedAmbientSourceDefect_coord_zero {W : PacketRequest m n k b}
    (T : PacketTest F n b W) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) (j₀ : Fin (n + k))
    (w : List (ComplexDerivativeSlot (n + k))) (dir : DefectDirection (n + k)) :
    evaluatedAmbientSourceDefect T.input z (fun y => y j₀) w dir = 0 := by
  by_cases hw : w = []
  · subst hw
    cases dir with
    | independent l =>
      exact coordinate_independent_defect_zero j₀ [] l (T.input z)
    | path =>
      have hAn := PacketTest.input_analyticAt T
        (T.room_ordinary_range hz).1 (T.geometry.path_domain sign j hz)
      have hcoordAn : AnalyticAt ℂ (fun y => T.input y j₀) z :=
        analyticAt_pi_iff.mp hAn j₀
      exact analyticPathSourceDefect_zero hcoordAn
  · obtain ⟨c, hc, _⟩ := coordinate_nonempty_jet j₀ w hw
    cases dir with
    | independent l =>
      simp only [evaluatedAmbientSourceDefect, ambientSourceDefect, hc]
      simp
    | path =>
      simp only [evaluatedAmbientSourceDefect, ambientSourceDefect, hc]
      simp

open Hilbert16.ExponentialMonomial in
private theorem evaluatedAmbientSourceDefect_congr {W : PacketRequest m n k b}
    (T : PacketTest F n b W) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    {f g : ComplexSpace (n + k) → ℂ} {U : Set (ComplexSpace (n + k))} (hU : IsOpen U)
    (hx : T.input z ∈ U) (heq : Set.EqOn f g U)
    (w : List (ComplexDerivativeSlot (n + k))) (dir : DefectDirection (n + k)) :
    evaluatedAmbientSourceDefect T.input z f w dir =
      evaluatedAmbientSourceDefect T.input z g w dir := by
  cases dir with
  | independent l =>
    exact ambientSourceDefect_congr_nhds hU _ _ (fun x => x) (T.input z) hx differentiableAt_id heq w
  | path =>
    exact ambientSourceDefect_congr_nhds hU _ _ T.input z hx (input_differentiableAt_room T hz) heq w

open Hilbert16.ExponentialMonomial in
private theorem evaluatedAmbientSourceDefect_neg {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (z : ℂ) (f : ComplexSpace (n + k) → ℂ)
    (w : List (ComplexDerivativeSlot (n + k))) (dir : DefectDirection (n + k)) :
    evaluatedAmbientSourceDefect T.input z (fun y => -f y) w dir =
      -evaluatedAmbientSourceDefect T.input z f w dir := by
  cases dir with
  | independent l => exact ambientSourceDefect_neg _ _ (fun x => x) (T.input z) f w
  | path => exact ambientSourceDefect_neg _ _ T.input z f w

open Hilbert16.ExponentialMonomial in
private theorem evaluatedAmbientSourceDefect_append {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (z : ℂ) (f : ComplexSpace (n + k) → ℂ)
    (w₁ w₂ : List (ComplexDerivativeSlot (n + k))) (dir : DefectDirection (n + k)) :
    evaluatedAmbientSourceDefect T.input z (complexIndependentJet w₂ f) w₁ dir =
      evaluatedAmbientSourceDefect T.input z f (w₁ ++ w₂) dir := by
  cases dir with
  | independent l => exact ambientSourceDefect_append _ _ (fun x => x) (T.input z) f w₁ w₂
  | path => exact ambientSourceDefect_append _ _ T.input z f w₁ w₂

open Hilbert16.ExponentialMonomial in
private theorem evaluatedAmbientSourceDefect_add {W : PacketRequest m n k b}
    (T : PacketTest F n b W) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    {f g : ComplexSpace (n + k) → ℂ} {U : Set (ComplexSpace (n + k))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (hx : T.input z ∈ U)
    (w : List (ComplexDerivativeSlot (n + k))) (dir : DefectDirection (n + k)) :
    evaluatedAmbientSourceDefect T.input z (fun y => f y + g y) w dir =
      evaluatedAmbientSourceDefect T.input z f w dir +
        evaluatedAmbientSourceDefect T.input z g w dir := by
  cases dir with
  | independent l =>
    exact ambientSourceDefect_add hU hf hg _ _ (fun x => x) (T.input z) hx differentiableAt_id w
  | path =>
    exact ambientSourceDefect_add hU hf hg _ _ T.input z hx (input_differentiableAt_room T hz) w

open Hilbert16.ExponentialMonomial in
private theorem evaluatedAmbientSourceDefect_const_mul {W : PacketRequest m n k b}
    (T : PacketTest F n b W) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    {f : ComplexSpace (n + k) → ℂ} {U : Set (ComplexSpace (n + k))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (c : ℂ) (hx : T.input z ∈ U)
    (w : List (ComplexDerivativeSlot (n + k))) (dir : DefectDirection (n + k)) :
    evaluatedAmbientSourceDefect T.input z (fun y => c * f y) w dir =
      c * evaluatedAmbientSourceDefect T.input z f w dir := by
  cases dir with
  | independent l =>
    exact ambientSourceDefect_const_mul hU hf c _ _ (fun x => x) (T.input z) hx differentiableAt_id w
  | path =>
    exact ambientSourceDefect_const_mul hU hf c _ _ T.input z hx (input_differentiableAt_room T hz) w

open Hilbert16.ExponentialMonomial in
private theorem evaluatedAmbientSourceDefect_finset_sum {W : PacketRequest m n k b}
    (T : PacketTest F n b W) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    {ι : Type*} (s : Finset ι) {A : ι → ComplexSpace (n + k) → ℂ}
    {U : Set (ComplexSpace (n + k))} (hU : IsOpen U)
    (hA : ∀ q ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (A q) U) (hx : T.input z ∈ U)
    (w : List (ComplexDerivativeSlot (n + k))) (dir : DefectDirection (n + k)) :
    evaluatedAmbientSourceDefect T.input z (fun y => ∑ q ∈ s, A q y) w dir =
      ∑ q ∈ s, evaluatedAmbientSourceDefect T.input z (A q) w dir := by
  cases dir with
  | independent l =>
    exact ambientSourceDefect_finset_sum s hU hA _ _ (fun x => x) (T.input z) hx differentiableAt_id w
  | path =>
    exact ambientSourceDefect_finset_sum s hU hA _ _ T.input z hx (input_differentiableAt_room T hz) w

open Hilbert16.ExponentialMonomial in
private theorem evaluatedAmbientSourceDefect_exp {W : PacketRequest m n k b}
    (T : PacketTest F n b W) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    {g : ComplexSpace (n + k) → ℂ} {U : Set (ComplexSpace (n + k))} (hU : IsOpen U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (hx : T.input z ∈ U)
    (w : List (ComplexDerivativeSlot (n + k))) (dir : DefectDirection (n + k)) :
    evaluatedAmbientSourceDefect T.input z (fun y => Complex.exp (g y)) w dir =
      ((exponentialSourceForm w).map fun t =>
        t.factor g (T.input z) *
          evaluatedAmbientSourceDefect T.input z g t.sourceWord dir).sum := by
  cases dir with
  | independent l =>
    exact ambientSourceDefect_exp hU hg _ _ (fun x => x) (T.input z) hx differentiableAt_id w
  | path =>
    exact ambientSourceDefect_exp hU hg _ _ T.input z hx (input_differentiableAt_room T hz) w

open Hilbert16.ExponentialMonomial in
private def currentRoomLin {C : PacketCore Tag F n b} (sign : Bool) (band l : Fin m)
    (S : CurrentRoom C sign band) (y : ComplexSpace (n + k)) : ℂ :=
  (∑ q ∈ Finset.univ.filter (fun q : Fin m => l < q), (F.coefficient l q : ℂ) * S.scaleValue q y) +
    (C.background sign band l).value (S.background l) y

open Hilbert16.ExponentialMonomial in
private theorem currentRoomLin_smooth {C : PacketCore Tag F n b} (sign : Bool) (band l : Fin m)
    (S : CurrentRoom C sign band) :
    ContDiffOn ℝ (⊤ : ℕ∞) (currentRoomLin sign band l S) S.domain := by
  refine (ContDiffOn.sum fun q _ => contDiffOn_const.mul (S.scale_smooth q)).add ?_
  exact ((C.background sign band l).smooth (S.background l)).mono
    (fun y hy => ((S.mem_domain y).mp hy).2 l)

open Hilbert16.ExponentialMonomial in
private theorem scaleValue_eq_exp_currentRoomLin {C : PacketCore Tag F n b} (sign : Bool)
    (band l : Fin m) (hl : l ∉ Set.range F.freeNode) (S : CurrentRoom C sign band)
    {y : ComplexSpace (n + k)} (hy : y ∈ S.domain) :
    S.scaleValue l y = Complex.exp (currentRoomLin sign band l S y) := by
  have hflag := (S.flag_equations y hy).2 l hl
  change Complex.exp ((C.logarithm sign band l).value (S.logarithm l) y) =
    Complex.exp (currentRoomLin sign band l S y)
  congr 1
  rw [hflag]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin m => l < q)]
  have hzero : ∑ q ∈ Finset.univ.filter (fun q : Fin m => ¬ l < q),
      (F.coefficient l q : ℂ) *
        Complex.exp ((C.logarithm sign band q).value (S.logarithm q) y) = 0 :=
    Finset.sum_eq_zero fun q hq => by
      have hle : q ≤ l := not_lt.mp (Finset.mem_filter.mp hq).2
      rw [F.triangular l q hle]
      simp
  rw [hzero, add_zero]
  rfl

open Hilbert16.ExponentialMonomial in
private structure ScaleSourceTerm (C : PacketCore Tag F n b) (sign : Bool) (band : Fin m) where
  node : Fin m
  word : List (ComplexDerivativeSlot (n + k))
  coeff : CurrentRoom C sign band → ComplexSpace (n + k) → ℂ

open Hilbert16.ExponentialMonomial in
private def scaleSourceTerms {C : PacketCore Tag F n b} (sign : Bool) (band : Fin m) :
    ℕ → Fin m → List (ComplexDerivativeSlot (n + k)) → List (ScaleSourceTerm C sign band)
  | 0, _, _ => []
  | d + 1, l, w =>
    letI : Decidable (l ∈ Set.range F.freeNode) := Classical.dec _
    if l ∈ Set.range F.freeNode then []
    else
      (exponentialSourceForm w).flatMap fun p =>
        ⟨l, p.sourceWord, fun S x => p.factor (currentRoomLin sign band l S) x⟩ ::
          ((Finset.univ.filter (fun q : Fin m => l < q)).toList.flatMap fun q =>
            (scaleSourceTerms sign band d q p.sourceWord).map fun t =>
              ⟨t.node, t.word, fun S x =>
                p.factor (currentRoomLin sign band l S) x * ((F.coefficient l q : ℂ) * t.coeff S x)⟩)

open Hilbert16.ExponentialMonomial in
private theorem scaleSourceTerms_scope {C : PacketCore Tag F n b} (sign : Bool) (band : Fin m) :
    ∀ (d : ℕ) (l : Fin m) (_hl : band ≤ l) (w : List (ComplexDerivativeSlot (n + k)))
      (t : ScaleSourceTerm C sign band),
      t ∈ scaleSourceTerms sign band d l w → band ≤ t.node ∧ t.word.Sublist w := by
  intro d
  induction d with
  | zero =>
    intro l _ w t ht
    simp [scaleSourceTerms] at ht
  | succ d ih =>
    intro l hl w t ht
    unfold scaleSourceTerms at ht
    split_ifs at ht with hfree
    · simp at ht
    · obtain ⟨p, hp, htp⟩ := List.mem_flatMap.mp ht
      have hpw : p.sourceWord.Sublist w := ((exponentialSourceForm_spec w).2 p hp).2.1
      rcases List.mem_cons.mp htp with rfl | htail
      · exact ⟨hl, hpw⟩
      · obtain ⟨q, hq, htq⟩ := List.mem_flatMap.mp htail
        have hlq : l < q := (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp htq
        obtain ⟨hqnode, hqword⟩ := ih q (hl.trans hlq.le) p.sourceWord t₀ ht₀
        exact ⟨hqnode, hqword.trans hpw⟩

open Hilbert16.ExponentialMonomial in
private theorem scaleSourceTerms_exact {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (sign : Bool) (band : Fin m)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign band).domain)
    (S : CurrentRoom C sign band) (hx : T.input z ∈ S.domain)
    (dir : DefectDirection (n + k)) :
    ∀ (d : ℕ) (l : Fin m), m - l.val ≤ d →
      ∀ (w : List (ComplexDerivativeSlot (n + k))),
        evaluatedAmbientSourceDefect T.input z (S.scaleValue l) w dir =
          ((scaleSourceTerms sign band d l w).map fun t =>
            t.coeff S (T.input z) *
              evaluatedAmbientSourceDefect T.input z
                ((C.background sign band t.node).value (S.background t.node)) t.word dir).sum := by
  intro d
  induction d with
  | zero =>
    intro l hld
    have := l.isLt
    omega
  | succ d ih =>
    intro l hld w
    unfold scaleSourceTerms
    split_ifs with hfree
    · obtain ⟨e, rfl⟩ := hfree
      simp only [List.map_nil, List.sum_nil]
      have heq : Set.EqOn (S.scaleValue (F.freeNode e))
          (fun y => y (Fin.natAdd n e)) S.domain := fun y hy => S.free_scale e y hy
      rw [evaluatedAmbientSourceDefect_congr T hz S.domain_open hx heq w dir]
      exact evaluatedAmbientSourceDefect_coord_zero T hz (Fin.natAdd n e) w dir
    · have hexp_eq : Set.EqOn (S.scaleValue l)
          (fun y => Complex.exp (currentRoomLin sign band l S y)) S.domain :=
        fun y hy => scaleValue_eq_exp_currentRoomLin sign band l hfree S hy
      have hlin_smooth := currentRoomLin_smooth sign band l S
      rw [evaluatedAmbientSourceDefect_congr T hz S.domain_open hx hexp_eq w dir,
        evaluatedAmbientSourceDefect_exp T hz S.domain_open hlin_smooth hx w dir,
        List.map_flatMap, list_sum_flatMap]
      apply list_sum_congr
      intro p _
      have hsum_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => ∑ q ∈ Finset.univ.filter (fun q : Fin m => l < q),
            (F.coefficient l q : ℂ) * S.scaleValue q y) S.domain :=
        ContDiffOn.sum fun q _ => contDiffOn_const.mul (S.scale_smooth q)
      have hbg_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
          ((C.background sign band l).value (S.background l)) S.domain :=
        ((C.background sign band l).smooth (S.background l)).mono
          (fun y hy => ((S.mem_domain y).mp hy).2 l)
      have hlin_def : evaluatedAmbientSourceDefect T.input z
            (currentRoomLin sign band l S) p.sourceWord dir =
          (∑ q ∈ Finset.univ.filter (fun q : Fin m => l < q),
            (F.coefficient l q : ℂ) *
              evaluatedAmbientSourceDefect T.input z (S.scaleValue q) p.sourceWord dir) +
            evaluatedAmbientSourceDefect T.input z
              ((C.background sign band l).value (S.background l)) p.sourceWord dir := by
        unfold currentRoomLin
        rw [evaluatedAmbientSourceDefect_add T hz S.domain_open hsum_smooth hbg_smooth hx
          p.sourceWord dir,
          evaluatedAmbientSourceDefect_finset_sum T hz _ S.domain_open
            (fun q _ => contDiffOn_const.mul (S.scale_smooth q)) hx p.sourceWord dir]
        congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        exact evaluatedAmbientSourceDefect_const_mul T hz S.domain_open (S.scale_smooth q)
          (F.coefficient l q : ℂ) hx p.sourceWord dir
      rw [hlin_def, mul_add, add_comm, List.map_cons, List.sum_cons]
      congr 1
      rw [← Finset.sum_map_toList (Finset.univ.filter (fun q : Fin m => l < q))
        (fun q => (F.coefficient l q : ℂ) *
          evaluatedAmbientSourceDefect T.input z (S.scaleValue q) p.sourceWord dir),
        ← list_sum_map_mul_left, List.map_flatMap, list_sum_flatMap]
      apply list_sum_congr
      intro q hq
      have hlq : l < q := (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
      have hqd : m - q.val ≤ d := by have := q.isLt; omega
      rw [ih q hqd p.sourceWord, ← list_sum_map_mul_left, ← list_sum_map_mul_left, List.map_map]
      apply list_sum_congr
      intro t _
      simp only [Function.comp_apply]
      ring

open Hilbert16.ExponentialMonomial in
private def scaleSourceCoeff {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {T : PacketTest F n b W} (E : PacketEvaluation C T) (sign : Bool) (band : Fin m)
    (t : ScaleSourceTerm C sign band) (z : ℂ) : ℂ :=
  letI : Decidable (z ∈ (T.geometry.room sign band).domain) := Classical.dec _
  if hz : z ∈ (T.geometry.room sign band).domain then
    -t.coeff (exists_band_room E sign band hz).choose (T.input z)
  else 0

open Hilbert16.ExponentialMonomial in
private theorem owningDerivative_liftedDefect_eq {C : PacketCore Tag F n b}
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (E : PacketEvaluation C T) (sign : Bool) (band : Fin m)
    (slot : ComplexDerivativeSlot (n + k))
    (word : List (ComplexDerivativeSlot (n + k))) (dir : DefectDirection (n + k))
    {z : ℂ} (hz : z ∈ (T.geometry.room sign band).domain) :
    liftedDefect (owningDerivativeEvaluation E sign band slot) word dir z =
      ((scaleSourceTerms sign band m band (word ++ [slot])).map fun t =>
        scaleSourceCoeff E sign band t z *
          liftedDefect (E.background sign band t.node) t.word dir z).sum := by
  have hspec := (exists_band_room E sign band hz).choose_spec
  set S := (exists_band_room E sign band hz).choose
  have hx : T.input z ∈ S.domain := hspec.1
  have hlift : S.lift = E.lift sign band := hspec.2.1
  have hroom_open : IsOpen (T.geometry.room sign band).domain :=
    bandRoom_domain_open (T.geometry.room sign band)
  have hinput_cont : ContinuousAt T.input z :=
    (input_differentiableAt_room T hz).continuousAt
  let hrep_own : RepresentativeAt (owningDerivativeFunction C sign band slot)
      (owningDerivativeEvaluation E sign band slot).lift (T.input z) :=
    ⟨S, hx, hlift⟩
  have hown := liftedDefect_at_representative (owningDerivativeEvaluation E sign band slot)
    hroom_open Set.Subset.rfl hz hinput_cont hrep_own word dir
  change liftedDefect (owningDerivativeEvaluation E sign band slot) word dir z =
    evaluatedAmbientSourceDefect T.input z
      (fun y => -complexIndependentJet [slot] (S.scaleValue band) y) word dir at hown
  rw [evaluatedAmbientSourceDefect_neg T z _ word dir,
    evaluatedAmbientSourceDefect_append T z (S.scaleValue band) word [slot] dir] at hown
  rw [hown, scaleSourceTerms_exact T sign band hz S hx dir m band (by omega) (word ++ [slot]),
    neg_eq_neg_one_mul, ← list_sum_map_mul_left]
  apply list_sum_congr
  intro t _
  let hrep_bg : RepresentativeAt (C.background sign band t.node)
      (E.background sign band t.node).lift (T.input z) :=
    ⟨S.background t.node, ((S.mem_domain (T.input z)).mp hx).2 t.node,
      (S.background_lift t.node).trans (hlift.trans (E.background_lift sign band t.node).symm)⟩
  have hbg := liftedDefect_at_representative (E.background sign band t.node)
    hroom_open Set.Subset.rfl hz hinput_cont hrep_bg t.word dir
  change liftedDefect (E.background sign band t.node) t.word dir z =
    evaluatedAmbientSourceDefect T.input z
      ((C.background sign band t.node).value (S.background t.node)) t.word dir at hbg
  simp only [scaleSourceCoeff, hz, dite_true, ← hbg]
  ring

open Hilbert16.ExponentialMonomial in
private theorem norm_jet_list_prod_le {d : ℕ} (f : ComplexSpace d → ℂ) (x : ComplexSpace d)
    (u : List (ComplexDerivativeSlot d)) {B : ℝ} (hB1 : 1 ≤ B) (hf : SubJetBound f x u B)
    (us : List (List (ComplexDerivativeSlot d))) (hus : ∀ v ∈ us, v.Sublist u) :
    ‖(us.map fun v => complexIndependentJet v f x).prod‖ ≤ B ^ us.length := by
  induction us with
  | nil => simp
  | cons v us ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', norm_mul]
    exact mul_le_mul (hf v (hus v List.mem_cons_self))
      (ih fun v' hv' => hus v' (List.mem_cons_of_mem v hv'))
      (norm_nonneg _) (by linarith)

open Hilbert16.ExponentialMonomial in
private theorem exponentialSourceForm_factorWords_length {d : ℕ}
    (w : List (ComplexDerivativeSlot d)) {p : ExponentialSourceTerm d}
    (hp : p ∈ exponentialSourceForm w) : p.factorWords.length ≤ w.length := by
  unfold exponentialSourceForm at hp
  obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp
  have hshape := (expJetForm_shape w q hq).2
  simp only [List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | ⟨i, _, rfl⟩
  · exact hshape
  · exact (List.length_eraseIdx_le q.2 i.val).trans hshape

open Hilbert16.ExponentialMonomial in
private def scaleTermExp (m N : ℕ) : ℕ :=
  ((2 * (N + 1)) ^ m + 1) * N + 2

open Hilbert16.ExponentialMonomial in
private theorem currentRoomLin_subJetBound {C : PacketCore Tag F n b} (sign : Bool) (band : Fin m)
    (S : CurrentRoom C sign band) {x : ComplexSpace (n + k)} (hx : x ∈ S.domain)
    (u : List (ComplexDerivativeSlot (n + k))) {B M : ℝ} (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hbg : ∀ l, band ≤ l →
      SubJetBound (fun y => (C.background sign band l).value (S.background l) y) x u B)
    (hval : ∀ l, band ≤ l → ‖S.scaleValue l x‖ ≤ M)
    (l : Fin m) (hl : band ≤ l) :
    SubJetBound (currentRoomLin sign band l S) x u
      ((scaleJetConst F u.length * B * M) ^ ((2 * (u.length + 1)) ^ m + 1)) := by
  set Λ := scaleJetConst F u.length * B * M with hΛdef
  have hκ1 := one_le_scaleJetConst F u.length
  have hΛ1 : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hκ1 hB) hM
  set E' := (2 * (u.length + 1)) ^ m with hE'
  have hlater : ∀ q ∈ Finset.univ.filter (fun q : Fin m => l < q),
      SubJetBound (S.scaleValue q) x u (Λ ^ E') := by
    intro q hq
    have hlq : l < q := (Finset.mem_filter.mp hq).2
    have hqB := currentRoom_scale_subJetBound S hx u hB hM band hbg hval q (hl.trans hlq.le)
    refine hqB.mono (pow_le_pow_right₀ hΛ1 (Nat.pow_le_pow_right (by omega) (by omega)))
  have hsumB : SubJetBound
      (fun y => ∑ q ∈ Finset.univ.filter (fun q : Fin m => l < q),
        (F.coefficient l q : ℂ) * S.scaleValue q y) x u
      (∑ q ∈ Finset.univ.filter (fun q : Fin m => l < q),
        (2 : ℝ) ^ u.length * ‖(F.coefficient l q : ℂ)‖ * Λ ^ E') :=
    subJetBound_finset_sum _ S.domain_open
      (fun q _ => contDiffOn_const.mul (S.scale_smooth q)) hx
      (fun q hq => subJetBound_const_mul S.domain_open (S.scale_smooth q) hx _ (hlater q hq))
  have hbgsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => (C.background sign band l).value (S.background l) y) S.domain :=
    ((C.background sign band l).smooth (S.background l)).mono
      (fun y hy => ((S.mem_domain y).mp hy).2 l)
  have hhB : SubJetBound (currentRoomLin sign band l S) x u
      ((∑ q ∈ Finset.univ.filter (fun q : Fin m => l < q),
        (2 : ℝ) ^ u.length * ‖(F.coefficient l q : ℂ)‖ * Λ ^ E') + B) :=
    subJetBound_add S.domain_open
      (ContDiffOn.sum fun q _ => contDiffOn_const.mul (S.scale_smooth q)) hbgsmooth hx
      hsumB (hbg l hl)
  refine hhB.mono ?_
  have hΛE : 1 ≤ Λ ^ E' := one_le_pow₀ hΛ1
  have hcoef : ∑ q ∈ Finset.univ.filter (fun q : Fin m => l < q), ‖(F.coefficient l q : ℂ)‖ ≤
      ∑ i', ∑ q, |F.coefficient i' q| := by
    calc _ ≤ ∑ q, ‖(F.coefficient l q : ℂ)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _)
      _ = ∑ q, |F.coefficient l q| := by simp [Complex.norm_real]
      _ ≤ _ := Finset.single_le_sum (f := fun i' => ∑ q, |F.coefficient i' q|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ l)
  have hsum_le : (∑ q ∈ Finset.univ.filter (fun q : Fin m => l < q),
      (2 : ℝ) ^ u.length * ‖(F.coefficient l q : ℂ)‖ * Λ ^ E') ≤
      (2 : ℝ) ^ u.length * (∑ i', ∑ q, |F.coefficient i' q|) * Λ ^ E' := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcoef (by positivity)) (by linarith)
  have hκ2 : (2 : ℝ) ^ u.length * (1 + ∑ i', ∑ q, |F.coefficient i' q|) ≤
      scaleJetConst F u.length := by
    unfold scaleJetConst
    have : (0 : ℝ) ≤ (u.length.factorial : ℝ) := Nat.cast_nonneg _
    linarith
  have hsumc : 0 ≤ ∑ i', ∑ q, |F.coefficient i' q| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc1 : (1 : ℝ) ≤ 2 ^ u.length := one_le_pow₀ (by norm_num)
  have hB0 : 0 ≤ B := by linarith
  have h1 := le_mul_of_one_le_right
    (by positivity : 0 ≤ (2 : ℝ) ^ u.length * (∑ i', ∑ q, |F.coefficient i' q|) * Λ ^ E') hB
  have h2 : (1 * B) * 1 ≤ ((2 : ℝ) ^ u.length * B) * Λ ^ E' :=
    mul_le_mul (mul_le_mul_of_nonneg_right hc1 hB0) hΛE (by norm_num) (by positivity)
  have h3 : (2 : ℝ) ^ u.length * (1 + ∑ i', ∑ q, |F.coefficient i' q|) * B * Λ ^ E' =
      (2 : ℝ) ^ u.length * B * Λ ^ E' +
        (2 : ℝ) ^ u.length * (∑ i', ∑ q, |F.coefficient i' q|) * Λ ^ E' * B := by ring
  calc (∑ q ∈ Finset.univ.filter (fun q : Fin m => l < q),
        (2 : ℝ) ^ u.length * ‖(F.coefficient l q : ℂ)‖ * Λ ^ E') + B
      ≤ (2 : ℝ) ^ u.length * (1 + ∑ i', ∑ q, |F.coefficient i' q|) * B * Λ ^ E' := by linarith
    _ ≤ scaleJetConst F u.length * B * Λ ^ E' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ2 hB0) (by linarith)
    _ ≤ Λ * Λ ^ E' := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      calc scaleJetConst F u.length * B = scaleJetConst F u.length * B * 1 := (mul_one _).symm
        _ ≤ Λ := mul_le_mul_of_nonneg_left hM (by positivity)
    _ = Λ ^ (E' + 1) := by ring

open Hilbert16.ExponentialMonomial in
private theorem scaleSourceTerms_coeff_bound {C : PacketCore Tag F n b} (sign : Bool) (band : Fin m)
    (S : CurrentRoom C sign band) {x : ComplexSpace (n + k)} (hx : x ∈ S.domain)
    (u : List (ComplexDerivativeSlot (n + k))) {B M : ℝ} (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hbg : ∀ l, band ≤ l →
      SubJetBound (fun y => (C.background sign band l).value (S.background l) y) x u B)
    (hval : ∀ l, band ≤ l → ‖S.scaleValue l x‖ ≤ M) :
    ∀ (d : ℕ) (l : Fin m), band ≤ l →
      ∀ (w : List (ComplexDerivativeSlot (n + k))), w.Sublist u →
        ∀ t ∈ scaleSourceTerms sign band d l w,
          ‖t.coeff S x‖ ≤
            (scaleJetConst F u.length * B * M) ^ (d * scaleTermExp m u.length) := by
  set Λ := scaleJetConst F u.length * B * M
  have hκ1 := one_le_scaleJetConst F u.length
  have hΛ1 : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hκ1 hB) hM
  have hMΛ : M ≤ Λ := by
    have : 1 ≤ scaleJetConst F u.length * B := one_le_mul_of_one_le_of_one_le hκ1 hB
    calc M = 1 * M := (one_mul M).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by linarith)
  intro d
  induction d with
  | zero =>
    intro l _ w _ t ht
    simp [scaleSourceTerms] at ht
  | succ d ih =>
    intro l hl w hwu t ht
    unfold scaleSourceTerms at ht
    split_ifs at ht with hfree
    · simp at ht
    · obtain ⟨p, hp, htp⟩ := List.mem_flatMap.mp ht
      have hp_spec := (exponentialSourceForm_spec w).2 p hp
      have hp_len := (exponentialSourceForm_factorWords_length w hp).trans hwu.length_le
      have hlinB := currentRoomLin_subJetBound sign band S hx u hB hM hbg hval l hl
      set E₁ := (2 * (u.length + 1)) ^ m + 1
      have hΛE₁ : 1 ≤ Λ ^ E₁ := one_le_pow₀ hΛ1
      have hprod_le : ‖(p.factorWords.map fun v =>
          complexIndependentJet v (currentRoomLin sign band l S) x).prod‖ ≤
          (Λ ^ E₁) ^ u.length := by
        calc _ ≤ (Λ ^ E₁) ^ p.factorWords.length :=
              norm_jet_list_prod_le _ x u hΛE₁ hlinB p.factorWords
                (fun v hv => (hp_spec.2.2 v hv).trans hwu)
          _ ≤ (Λ ^ E₁) ^ u.length := pow_le_pow_right₀ hΛE₁ hp_len
      have hexp_le : ‖Complex.exp (currentRoomLin sign band l S x)‖ ≤ Λ := by
        rw [← scaleValue_eq_exp_currentRoomLin sign band l hfree S hx]
        exact (hval l hl).trans hMΛ
      have hfac_le : ‖p.factor (currentRoomLin sign band l S) x‖ ≤
          Λ ^ (E₁ * u.length + 1) := by
        unfold ExponentialSourceTerm.factor
        rw [hp_spec.1, one_mul, norm_mul, pow_succ, pow_mul]
        exact mul_le_mul hprod_le hexp_le (norm_nonneg _) (by positivity)
      rcases List.mem_cons.mp htp with rfl | htail
      · refine hfac_le.trans (pow_le_pow_right₀ hΛ1 ?_)
        have hste : E₁ * u.length + 1 ≤ scaleTermExp m u.length := by
          change E₁ * u.length + 1 ≤ E₁ * u.length + 2
          omega
        exact hste.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos d))
      · obtain ⟨q, hq, htq⟩ := List.mem_flatMap.mp htail
        have hlq : l < q := (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp htq
        have ht₀_le := ih q (hl.trans hlq.le) p.sourceWord (hp_spec.2.1.trans hwu) t₀ ht₀
        have hcoef_le : ‖(F.coefficient l q : ℂ)‖ ≤ Λ := by
          have h1 : ‖(F.coefficient l q : ℂ)‖ ≤ ∑ i', ∑ q', |F.coefficient i' q'| := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            have hq_le : |F.coefficient l q| ≤ ∑ q', |F.coefficient l q'| :=
              Finset.single_le_sum (f := fun q' => |F.coefficient l q'|)
                (fun _ _ => abs_nonneg _) (Finset.mem_univ q)
            exact hq_le.trans (Finset.single_le_sum
              (f := fun i' => ∑ q', |F.coefficient i' q'|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ l))
          have h2 : ∑ i', ∑ q', |F.coefficient i' q'| ≤ scaleJetConst F u.length := by
            unfold scaleJetConst
            have hc1 : (1 : ℝ) ≤ 2 ^ u.length := one_le_pow₀ (by norm_num)
            have hsum0 : 0 ≤ 1 + ∑ i', ∑ q', |F.coefficient i' q'| := by
              have : 0 ≤ ∑ i', ∑ q', |F.coefficient i' q'| :=
                Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
              linarith
            have h3 := le_mul_of_one_le_left hsum0 hc1
            have : (0 : ℝ) ≤ (u.length.factorial : ℝ) := Nat.cast_nonneg _
            linarith
          have hBM : 1 ≤ B * M := one_le_mul_of_one_le_of_one_le hB hM
          calc ‖(F.coefficient l q : ℂ)‖ ≤ scaleJetConst F u.length := h1.trans h2
            _ ≤ scaleJetConst F u.length * (B * M) :=
              le_mul_of_one_le_right (by linarith) hBM
            _ = scaleJetConst F u.length * B * M := by ring
        calc ‖p.factor (currentRoomLin sign band l S) x *
              ((F.coefficient l q : ℂ) * t₀.coeff S x)‖
            = ‖p.factor (currentRoomLin sign band l S) x‖ *
              (‖(F.coefficient l q : ℂ)‖ * ‖t₀.coeff S x‖) := by
              rw [norm_mul, norm_mul]
          _ ≤ Λ ^ (E₁ * u.length + 1) * (Λ * Λ ^ (d * scaleTermExp m u.length)) := by
              refine mul_le_mul hfac_le (mul_le_mul hcoef_le ht₀_le (norm_nonneg _) (by linarith))
                (by positivity) (by positivity)
          _ = Λ ^ (d * scaleTermExp m u.length + scaleTermExp m u.length) := by
              have : scaleTermExp m u.length = E₁ * u.length + 2 := rfl
              rw [this, ← pow_succ', ← pow_add]
              congr 1
              omega
          _ = Λ ^ ((d + 1) * scaleTermExp m u.length) := by rw [Nat.succ_mul]

open Hilbert16.ExponentialMonomial in
private theorem scaleSourceCoeff_logPlusNorm_le {C : PacketCore Tag F n b}
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (E : PacketEvaluation C T) (sign : Bool) (band : Fin m)
    (u : List (ComplexDerivativeSlot (n + k))) (N : ℕ) (hN : u.length ≤ N)
    {t : ScaleSourceTerm C sign band} (ht : t ∈ scaleSourceTerms sign band m band u)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign band).domain)
    {V : ℝ} (hV1 : 1 ≤ V)
    (hbg : ∀ l, band ≤ l → ∀ v, v.Sublist u → logPlusNorm ((E.background sign band l).jet v z) ≤ V)
    (hscale : ∀ l, band ≤ l → logPlusNorm ((T.geometry.determination sign band).scale l z) ≤ V) :
    logPlusNorm (scaleSourceCoeff E sign band t z) ≤
      ((m * scaleTermExp m N : ℕ) : ℝ) * (Real.log (scaleJetConst F N) + 2) * V := by
  have hspec := (exists_band_room E sign band hz).choose_spec
  set S := (exists_band_room E sign band hz).choose
  have hx : T.input z ∈ S.domain := hspec.1
  have hlift : S.lift = E.lift sign band := hspec.2.1
  let Rm := currentTaylorRoom S (0 : Space m)
  have hxR : T.input z ∈ Rm.room.domain := hx
  have hV0 : 0 ≤ V := by linarith
  have hexpV1 : 1 ≤ Real.exp V := Real.one_le_exp hV0
  have hB : ∀ l, band ≤ l →
      SubJetBound (fun y => (C.background sign band l).value (S.background l) y)
        (T.input z) u (Real.exp V) := by
    intro l hl v hv
    have h1 := Rm.background_jet_at E hlift hz hxR l v
    rw [show (fun y => (C.background sign band l).value (S.background l) y) =
      (C.background sign band l).value (Rm.room.background l) from rfl, h1]
    exact norm_le_exp_of_logPlusNorm (hbg l hl v hv)
  have hval : ∀ l, band ≤ l → ‖S.scaleValue l (T.input z)‖ ≤ Real.exp V := by
    intro l hl
    rw [show S.scaleValue l (T.input z) = Rm.room.scaleValue l (T.input z)
      from rfl, Rm.scaleValue_at E hlift hz hxR l]
    exact norm_le_exp_of_logPlusNorm (hscale l hl)
  have hcoeff := scaleSourceTerms_coeff_bound sign band S hx u hexpV1 hexpV1 hB hval
    m band le_rfl u (List.Sublist.refl u) t ht
  set κ := scaleJetConst F u.length
  have hκ1 : 1 ≤ κ := one_le_scaleJetConst F _
  set Λ := κ * Real.exp V * Real.exp V with hΛ
  have hΛ1 : 1 ≤ Λ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hκ1 hexpV1) hexpV1
  set e := m * scaleTermExp m u.length
  have hpow1 : 1 ≤ Λ ^ e := one_le_pow₀ hΛ1
  have hnorm : ‖scaleSourceCoeff E sign band t z‖ ≤ Λ ^ e := by
    simp only [scaleSourceCoeff, hz, dite_true, norm_neg]
    exact hcoeff
  have hlog : logPlusNorm (scaleSourceCoeff E sign band t z) ≤ (e : ℝ) * Real.log Λ := by
    unfold logPlusNorm
    have hmax : max 1 ‖scaleSourceCoeff E sign band t z‖ ≤ Λ ^ e := max_le hpow1 hnorm
    calc _ ≤ Real.log (Λ ^ e) := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
      _ = (e : ℝ) * Real.log Λ := by rw [Real.log_pow]
  have hlogΛ : Real.log Λ = Real.log κ + V + V := by
    rw [hΛ, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have hκ0 : 0 ≤ Real.log κ := Real.log_nonneg hκ1
  have hκle : Real.log κ ≤ Real.log (scaleJetConst F N) :=
    Real.log_le_log (by linarith) (scaleJetConst_mono F hN)
  have he_le : e ≤ m * scaleTermExp m N := by
    refine Nat.mul_le_mul_left m ?_
    unfold scaleTermExp
    have hp : (2 * (u.length + 1)) ^ m ≤ (2 * (N + 1)) ^ m :=
      Nat.pow_le_pow_left (by omega) m
    exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right hp 1) hN) 2
  have he_cast : (e : ℝ) ≤ ((m * scaleTermExp m N : ℕ) : ℝ) := by exact_mod_cast he_le
  have hinner : Real.log κ + V + V ≤ (Real.log (scaleJetConst F N) + 2) * V := by
    have h1 : Real.log κ ≤ Real.log (scaleJetConst F N) * V :=
      hκle.trans (le_mul_of_one_le_right (Real.log_nonneg (one_le_scaleJetConst F N)) hV1)
    linarith
  calc logPlusNorm (scaleSourceCoeff E sign band t z)
      ≤ (e : ℝ) * Real.log Λ := hlog
    _ = (e : ℝ) * (Real.log κ + V + V) := by rw [hlogΛ]
    _ ≤ ((m * scaleTermExp m N : ℕ) : ℝ) * ((Real.log (scaleJetConst F N) + 2) * V) :=
        mul_le_mul he_cast hinner (by linarith) (Nat.cast_nonneg _)
    _ = ((m * scaleTermExp m N : ℕ) : ℝ) * (Real.log (scaleJetConst F N) + 2) * V := by ring

open Hilbert16.ExponentialMonomial in
private theorem scaleSourceCoeff_active_loss {C : PacketCore Tag F n b}
    {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
    {E : ∀ a, PacketEvaluation C (A.test a)} (B : DifferentiatedPacketBounds A E) (eta c0 : ℝ) (hEta : 0 ≤ eta) (hc0 : 0 ≤ c0)
    (Hs : RateThreshold m)
    (hSource : NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData eta c0 Hs)
    (s : PacketSourceIndex B.toUniformPacketBounds)
    (u : List (ComplexDerivativeSlot (n + k))) (N : ℕ) (hN : u.length ≤ N)
    (hwords : ∀ v, v.Sublist u → v ∈ W.derivatives)
    {t : ScaleSourceTerm C s.sign s.band} (ht : t ∈ scaleSourceTerms s.sign s.band m s.band u)
    {z : ℂ} (hz : z ∈ ((A.test s.member).geometry.room s.sign s.band).domain)
    (hz_act : z ∈ s.active)
    (hHs : Hs.Ready (A.test s.member).path z.re) :
    logPlusNorm (scaleSourceCoeff (E s.member) s.sign s.band t z) ≤
      ((((m * scaleTermExp m N : ℕ) : ℝ) * (Real.log (scaleJetConst F N) + 2) + 1) *
        max 1 B.sourcePrecision⁻¹) *
        (eta * s.term.cost z + c0 + 1) := by
  have hBr := hz_act.1.1.2.2
  have hv := hz_act.2
  set p_inv := max (1 : ℝ) B.sourcePrecision⁻¹
  have hp_inv1 : 1 ≤ p_inv := le_max_left 1 _
  have hp_inv_le : B.sourcePrecision⁻¹ ≤ p_inv := le_max_right 1 _
  have hloss_nonneg : 0 ≤ eta := hEta
  have hcost_pos : 0 < s.term.cost z := s.term.cost_positive z hz hBr hv
  have hBc_nonneg : 0 ≤ c0 := hc0
  set X := eta * s.term.cost z
  have hX0 : 0 ≤ X := mul_nonneg hloss_nonneg hcost_pos.le
  set V := p_inv * X + c0 + 1
  have hV1 : 1 ≤ V := by
    have : 0 ≤ p_inv * X := mul_nonneg (by linarith) hX0
    linarith
  have hbg_and_scale :
      (∀ l, s.band ≤ l → ∀ v, v.Sublist u →
        logPlusNorm (((E s.member).background s.sign s.band l).jet v z) ≤ V) ∧
      (∀ l, s.band ≤ l →
        logPlusNorm (((A.test s.member).geometry.determination s.sign s.band).scale l z) ≤ V) := by
    cases hm : s.term.mechanism with
    | cutoff c r hr hd hl cos hc =>
      have hnone : s.term.mechanism.joinIndex = none := by
        simp [hm, SourceMechanism.joinIndex]
      have hXV : X + c0 ≤ V := by
        have h1 : 1 * X ≤ p_inv * X := mul_le_mul_of_nonneg_right hp_inv1 hX0
        linarith
      constructor
      · intro l _ v hv_sub
        exact (hSource.cutoff_background_loss s hnone l v (hwords v hv_sub) z hz_act hHs).trans hXV
      · intro l hl_ge
        have h := hSource.cutoff_scale_loss s hnone s.sign s.band l hl_ge z hz_act hHs hz
        have habs : 0 ≤
            |(((A.test s.member).geometry.determination s.sign s.band).scale l z).re| :=
          abs_nonneg _
        linarith
    | join j' hj' =>
      have hsome : s.term.mechanism.joinIndex = some j' := by
        simp [hm, SourceMechanism.joinIndex]
      have hJ := hSource.join_factor_loss s j' hsome z hz_act hHs
      have hcomp := s.term.cost_comparison z hz hBr hv
      rw [hm] at hcomp
      change s.term.costLower * (A.test s.member).path.joinCost j' z.re ≤ s.term.cost z at hcomp
      have hprec_pos : 0 < B.sourcePrecision := B.sourcePrecision_positive
      have hcost_low : B.sourcePrecision ≤ s.term.costLower :=
        B.source_cost_lower s.member s.sign s.band s.atom s.requested s.word s.word_requested
          s.direction s.index
      have hjoin_le : B.sourcePrecision * (A.test s.member).path.joinCost j' z.re ≤
          s.term.cost z := by
        rcases le_or_gt 0 ((A.test s.member).path.joinCost j' z.re) with h0 | hneg
        · exact (mul_le_mul_of_nonneg_right hcost_low h0).trans hcomp
        · have : B.sourcePrecision * (A.test s.member).path.joinCost j' z.re ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hprec_pos.le hneg.le
          linarith
      have hjoin_inv : (A.test s.member).path.joinCost j' z.re ≤ p_inv * s.term.cost z := by
        have h1 : (A.test s.member).path.joinCost j' z.re =
            B.sourcePrecision⁻¹ *
              (B.sourcePrecision * (A.test s.member).path.joinCost j' z.re) := by
          rw [← mul_assoc, inv_mul_cancel₀ hprec_pos.ne', one_mul]
        rw [h1]
        calc B.sourcePrecision⁻¹ * (B.sourcePrecision * (A.test s.member).path.joinCost j' z.re)
            ≤ B.sourcePrecision⁻¹ * s.term.cost z :=
              mul_le_mul_of_nonneg_left hjoin_le (inv_nonneg.mpr hprec_pos.le)
          _ ≤ p_inv * s.term.cost z :=
              mul_le_mul_of_nonneg_right hp_inv_le hcost_pos.le
      have hJV : eta * (A.test s.member).path.joinCost j' z.re +
          c0 ≤ V := by
        have h1 : eta * (A.test s.member).path.joinCost j' z.re ≤ p_inv * X := by
          calc eta * (A.test s.member).path.joinCost j' z.re
              ≤ eta * (p_inv * s.term.cost z) :=
                mul_le_mul_of_nonneg_left hjoin_inv hloss_nonneg
            _ = p_inv * X := by ring
        linarith
      constructor
      · intro l _ v hv_sub
        exact (hJ.2.2.1 s.sign s.band l hj' v (hwords v hv_sub) hz).trans hJV
      · intro l hl_ge
        have h := hJ.2.2.2 s.sign s.band l hj' hl_ge hz
        have habs : 0 ≤
            |(((A.test s.member).geometry.determination s.sign s.band).scale l z).re| :=
          abs_nonneg _
        linarith
  have hcoeff := scaleSourceCoeff_logPlusNorm_le (E s.member) s.sign s.band u N hN ht hz hV1
    hbg_and_scale.1 hbg_and_scale.2
  set C₀ := ((m * scaleTermExp m N : ℕ) : ℝ) * (Real.log (scaleJetConst F N) + 2)
  have hC₀_nonneg : 0 ≤ C₀ := by
    have : 0 ≤ Real.log (scaleJetConst F N) := Real.log_nonneg (one_le_scaleJetConst F N)
    positivity
  have hV_le : V ≤ p_inv * (X + c0 + 1) := by
    have h : 0 ≤ (p_inv - 1) * (c0 + 1) := mul_nonneg (by linarith) (by linarith)
    dsimp only [V]
    nlinarith
  calc logPlusNorm (scaleSourceCoeff (E s.member) s.sign s.band t z)
      ≤ C₀ * V := hcoeff
    _ ≤ (C₀ + 1) * (p_inv * (X + c0 + 1)) :=
        mul_le_mul (by linarith) hV_le (by linarith) (by linarith)
    _ = ((C₀ + 1) * p_inv) * (X + c0 + 1) := by ring

private def strengthenPacketSource {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {T : PacketTest F n b W} {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {H₀ H : RateThreshold m} (s : PacketSource E sign j H₀)
    (hH : ∀ u, H.Ready T.path u → H₀.Ready T.path u) : PacketSource E sign j H where
  mechanism := s.mechanism
  value := s.value
  support := s.support
  cost := s.cost
  costLower := s.costLower
  costLower_positive := s.costLower_positive
  cost_comparison := fun z hz hr hv => s.cost_comparison z hz (hH z.re hr) hv
  cost_positive := fun z hz hr hv => s.cost_positive z hz (hH z.re hr) hv
  prefactor := s.prefactor
  prefactor_positive := s.prefactor_positive
  precision := s.precision
  precision_positive := s.precision_positive
  estimate := fun z hz hr => s.estimate z hz (hH z.re hr)

private structure SymbolSourceItem {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    (B : DifferentiatedPacketBounds A E) (a : ι) (sign : Bool) (band : Fin m)
    (H : RateThreshold m) (prec P reserve : ℝ) where
  source : PacketSource (E a) sign band H
  base : PacketSourceIndex B.toUniformPacketBounds
  base_member : base.member = a
  base_sign : base.sign = sign
  base_band : base.band = band
  precision_le : prec ≤ source.precision
  prefactor_le : source.prefactor ≤ P
  costLower_le : prec ≤ source.costLower
  mechanism_heq : HEq source.mechanism base.term.mechanism
  cost_eq : source.cost = base.term.cost
  precision_eq : source.precision = reserve * base.term.precision
  costLower_eq : source.costLower = base.term.costLower
  active_subset : ∀ z ∈ ((A.test a).geometry.room sign band).domain,
    H.Ready (A.test a).path z.re → source.value z ≠ 0 → z ∈ base.active
  cutoff_cert : source.mechanism.joinIndex = none →
    base.term.mechanism.joinIndex = none ∧
      ∀ z ∈ ((A.test a).geometry.room sign band).domain, H.Ready (A.test a).path z.re →
        source.value z ≠ 0 → z ∈ base.active ∧ source.cost z = base.term.cost z
  join_cert : ∀ j' : Fin m, source.mechanism.joinIndex = some j' →
    base.term.mechanism.joinIndex = some j' ∧
      (∀ z ∈ ((A.test a).geometry.room sign band).domain, H.Ready (A.test a).path z.re →
        source.value z ≠ 0 → z ∈ base.active) ∧
      B.joinReserve * (base.term.precision * base.term.costLower) ≤
        reserve * (source.precision * source.costLower)

open Hilbert16.ExponentialMonomial in
private def mkSymbolSourceItem {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    (B : DifferentiatedPacketBounds A E) (N : ℕ)
    (eta c0 : ℝ) (hEta : 0 ≤ eta) (hc0 : 0 ≤ c0)
    (Hs H : RateThreshold m)
    (hSource : NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData eta c0 Hs)
    (hHB : ∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons)
    (hHS : ∀ e ∈ Hs.comparisons, e ∈ H.comparisons)
    (hHs_loss : ∀ (s : PacketSourceIndex B.toUniformPacketBounds) (z : ℂ),
      z ∈ ((A.test s.member).geometry.room s.sign s.band).domain →
      Hs.Ready (A.test s.member).path z.re → s.term.value z ≠ 0 →
      ((((m * scaleTermExp m N : ℕ) : ℝ) * (Real.log (scaleJetConst F N) + 2) + 1) *
        max 1 B.sourcePrecision⁻¹) *
        (eta * s.term.cost z + c0 + 1) ≤
        (1 - (1 + B.joinReserve) / 2) * s.term.precision * s.term.cost z +
          ((((m * scaleTermExp m N : ℕ) : ℝ) * (Real.log (scaleJetConst F N) + 2) + 1) *
            max 1 B.sourcePrecision⁻¹) * (c0 + 1))
    (a : ι) (sign : Bool) (band : Fin m)
    (u : List (ComplexDerivativeSlot (n + k))) (hN : u.length ≤ N)
    (hwords : ∀ v, v.Sublist u → v ∈ W.derivatives)
    (direction : DefectDirection (n + k))
    (t : ScaleSourceTerm C sign band) (ht : t ∈ scaleSourceTerms sign band m band u)
    (q_b : Fin (B.sources a sign band (.background sign band t.node)
      (Or.inr (Or.inl ⟨t.node, rfl⟩)) t.word
      (hwords t.word (scaleSourceTerms_scope sign band m band le_rfl u t ht).2)
      direction).count) :
    SymbolSourceItem B a sign band H
      (((1 + B.joinReserve) / 2) * B.sourcePrecision)
      (B.constant * Real.exp
        (((((m * scaleTermExp m N : ℕ) : ℝ) * (Real.log (scaleJetConst F N) + 2) + 1) *
          max 1 B.sourcePrecision⁻¹) * (c0 + 1)))
      ((1 + B.joinReserve) / 2) :=
  let reserve : ℝ := (1 + B.joinReserve) / 2
  let K_loss : ℝ := ((((m * scaleTermExp m N : ℕ) : ℝ) * (Real.log (scaleJetConst F N) + 2) + 1) *
    max 1 B.sourcePrecision⁻¹) * (c0 + 1)
  have hres0 : 0 < reserve := by
    have := B.joinReserve_positive
    change 0 < (1 + B.joinReserve) / 2
    linarith
  have hres1 : reserve ≤ 1 := by
    have := B.joinReserve_lt_one
    change (1 + B.joinReserve) / 2 ≤ 1
    linarith
  let s_idx : PacketSourceIndex B.toUniformPacketBounds :=
    { member := a
      sign := sign
      band := band
      atom := .background sign band t.node
      requested := Or.inr (Or.inl ⟨t.node, rfl⟩)
      word := t.word
      word_requested := hwords t.word (scaleSourceTerms_scope sign band m band le_rfl u t ht).2
      direction := direction
      index := q_b }
  let region := (A.test a).sourceRegion B.threshold sign band (.background sign band t.node : PacketAtom C)
  let original : PacketSource (E a) sign band H :=
    strengthenPacketSource s_idx.term (fun _ hr e he => hr e (hHB e he))
  let s_str := sourceOnUse region original
  have active {z : ℂ} (hv : s_str.value z ≠ 0) : z ∈ s_idx.active :=
    sourceOnUse_active region original hv
  have hf_bound : ∀ z ∈ ((A.test a).geometry.room sign band).domain,
      H.Ready (A.test a).path z.re → s_str.value z ≠ 0 →
      logPlusNorm (scaleSourceCoeff (E a) sign band t z) ≤
        (1 - reserve) * s_str.precision * s_str.cost z + K_loss := by
    intro z hz hr hv
    have hSready : Hs.Ready (A.test a).path z.re := fun e he => hr e (hHS e he)
    exact (scaleSourceCoeff_active_loss B eta c0 hEta hc0 Hs hSource s_idx u N hN hwords ht hz (active hv) hSready).trans
      (hHs_loss s_idx z hz hSready (active hv).2)
  let prod := PacketSource.retainedProduct s_str (scaleSourceCoeff (E a) sign band t)
    reserve hres0 hres1 K_loss hf_bound
  let s' := prod.choose
  have hs' := prod.choose_spec
  { source := s'
    base := s_idx
    base_member := rfl
    base_sign := rfl
    base_band := rfl
    precision_le := by
      rw [hs'.2.2.2.2.1]
      exact mul_le_mul_of_nonneg_left
        (B.source_precision a sign band _ _ _ _ direction q_b) hres0.le
    prefactor_le := by
      rw [hs'.2.2.2.2.2]
      exact mul_le_mul_of_nonneg_right
        (B.source_prefactor a sign band _ _ _ _ direction q_b) (Real.exp_pos _).le
    costLower_le := by
      rw [hs'.2.2.2.1]
      have h1 : reserve * B.sourcePrecision ≤ 1 * B.sourcePrecision :=
        mul_le_mul_of_nonneg_right hres1 B.sourcePrecision_positive.le
      rw [one_mul] at h1
      exact h1.trans (B.source_cost_lower a sign band _ _ _ _ direction q_b)
    mechanism_heq := heq_of_eq hs'.1
    cost_eq := hs'.2.2.1
    precision_eq := hs'.2.2.2.2.1
    costLower_eq := hs'.2.2.2.1
    active_subset := by
      intro z hz hr hv
      rw [congrFun hs'.2.1 z] at hv
      exact active (right_ne_zero_of_mul hv)
    cutoff_cert := by
      intro hnone
      rw [hs'.1] at hnone
      refine ⟨hnone, fun z hz hr hv => ?_⟩
      rw [congrFun hs'.2.1 z] at hv
      exact ⟨active (right_ne_zero_of_mul hv),
        congrFun hs'.2.2.1 z⟩
    join_cert := by
      intro j' hj'
      rw [hs'.1] at hj'
      refine ⟨hj', ⟨fun z hz hr hv => ?_, ?_⟩⟩
      · rw [congrFun hs'.2.1 z] at hv
        exact active (right_ne_zero_of_mul hv)
      · rw [hs'.2.2.2.2.1, hs'.2.2.2.1]
        change B.joinReserve * (s_idx.term.precision * s_idx.term.costLower) ≤
          reserve * (reserve * s_idx.term.precision * s_idx.term.costLower)
        rw [show reserve * (reserve * s_idx.term.precision * s_idx.term.costLower) =
          (reserve * reserve) * (s_idx.term.precision * s_idx.term.costLower) by ring]
        have hres_sq : B.joinReserve ≤ reserve * reserve := by
          have hsq : 0 ≤ ((1 - B.joinReserve) / 2) ^ 2 := sq_nonneg _
          change B.joinReserve ≤ ((1 + B.joinReserve) / 2) * ((1 + B.joinReserve) / 2)
          nlinarith
        exact mul_le_mul_of_nonneg_right hres_sq
          (mul_nonneg s_idx.term.precision_positive.le s_idx.term.costLower_positive.le) }

open Hilbert16.ExponentialMonomial in
private theorem mkSymbolSourceItem_value {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    (B : DifferentiatedPacketBounds A E) (N : ℕ)
    (eta c0 : ℝ) (hEta : 0 ≤ eta) (hc0 : 0 ≤ c0)
    (Hs H : RateThreshold m)
    (hSource : NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData eta c0 Hs)
    (hHB : ∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons)
    (hHS : ∀ e ∈ Hs.comparisons, e ∈ H.comparisons)
    (hHs_loss : ∀ (s : PacketSourceIndex B.toUniformPacketBounds) (z : ℂ),
      z ∈ ((A.test s.member).geometry.room s.sign s.band).domain →
      Hs.Ready (A.test s.member).path z.re → s.term.value z ≠ 0 →
      ((((m * scaleTermExp m N : ℕ) : ℝ) * (Real.log (scaleJetConst F N) + 2) + 1) *
        max 1 B.sourcePrecision⁻¹) *
        (eta * s.term.cost z + c0 + 1) ≤
        (1 - (1 + B.joinReserve) / 2) * s.term.precision * s.term.cost z +
          ((((m * scaleTermExp m N : ℕ) : ℝ) * (Real.log (scaleJetConst F N) + 2) + 1) *
            max 1 B.sourcePrecision⁻¹) * (c0 + 1))
    (a : ι) (sign : Bool) (band : Fin m)
    (u : List (ComplexDerivativeSlot (n + k))) (hN : u.length ≤ N)
    (hwords : ∀ v, v.Sublist u → v ∈ W.derivatives)
    (direction : DefectDirection (n + k))
    (t : ScaleSourceTerm C sign band) (ht : t ∈ scaleSourceTerms sign band m band u)
    (q_b : Fin (B.sources a sign band (.background sign band t.node)
      (Or.inr (Or.inl ⟨t.node, rfl⟩)) t.word
      (hwords t.word (scaleSourceTerms_scope sign band m band le_rfl u t ht).2)
      direction).count) (z : ℂ)
    (hz : z ∈ (A.test a).sourceRegion B.threshold sign band (.background sign band t.node : PacketAtom C)) :
    (mkSymbolSourceItem B N eta c0 hEta hc0 Hs H hSource hHB hHS hHs_loss a sign band u hN hwords
      direction t ht q_b).source.value z =
      scaleSourceCoeff (E a) sign band t z *
        ((B.sources a sign band (.background sign band t.node)
          (Or.inr (Or.inl ⟨t.node, rfl⟩)) t.word
          (hwords t.word (scaleSourceTerms_scope sign band m band le_rfl u t ht).2)
          direction).source q_b).value z := by
  let reserve : ℝ := (1 + B.joinReserve) / 2
  let K_loss : ℝ := ((((m * scaleTermExp m N : ℕ) : ℝ) * (Real.log (scaleJetConst F N) + 2) + 1) *
    max 1 B.sourcePrecision⁻¹) * (c0 + 1)
  have hres0 : 0 < reserve := by
    have := B.joinReserve_positive
    change 0 < (1 + B.joinReserve) / 2
    linarith
  have hres1 : reserve ≤ 1 := by
    have := B.joinReserve_lt_one
    change (1 + B.joinReserve) / 2 ≤ 1
    linarith
  let s_idx : PacketSourceIndex B.toUniformPacketBounds :=
    { member := a
      sign := sign
      band := band
      atom := .background sign band t.node
      requested := Or.inr (Or.inl ⟨t.node, rfl⟩)
      word := t.word
      word_requested := hwords t.word (scaleSourceTerms_scope sign band m band le_rfl u t ht).2
      direction := direction
      index := q_b }
  let region := (A.test a).sourceRegion B.threshold sign band (.background sign band t.node : PacketAtom C)
  let original : PacketSource (E a) sign band H :=
    strengthenPacketSource s_idx.term (fun _ hr e he => hr e (hHB e he))
  let s_str := sourceOnUse region original
  have active {z : ℂ} (hv : s_str.value z ≠ 0) : z ∈ s_idx.active :=
    sourceOnUse_active region original hv
  have hf_bound : ∀ z ∈ ((A.test a).geometry.room sign band).domain,
      H.Ready (A.test a).path z.re → s_str.value z ≠ 0 →
      logPlusNorm (scaleSourceCoeff (E a) sign band t z) ≤
        (1 - reserve) * s_str.precision * s_str.cost z + K_loss := by
    intro z' hz' hr' hv'
    exact (scaleSourceCoeff_active_loss B eta c0 hEta hc0 Hs hSource s_idx u N hN hwords ht
      hz' (active hv') (fun e he => hr' e (hHS e he))).trans
      (hHs_loss s_idx z' hz' (fun e he => hr' e (hHS e he)) (active hv').2)
  refine (congrFun (PacketSource.retainedProduct s_str (scaleSourceCoeff (E a) sign band t)
    reserve hres0 hres1 K_loss hf_bound).choose_spec.2.1 z).trans ?_
  exact congrArg (scaleSourceCoeff (E a) sign band t z * ·) (sourceOnUse_value region original hz)

private def pmapFlatMap {α β : Type*} : (l : List α) → (∀ x ∈ l, List β) → List β
  | [], _ => []
  | a :: l, f =>
    f a List.mem_cons_self ++ pmapFlatMap l (fun x hx => f x (List.mem_cons_of_mem a hx))

private theorem length_pmapFlatMap_le_mul {α β : Type*} (l : List α) (f : ∀ x ∈ l, List β) (M : ℕ)
    (hM : ∀ x (hx : x ∈ l), (f x hx).length ≤ M) :
    (pmapFlatMap l f).length ≤ l.length * M := by
  induction l with
  | nil => simp [pmapFlatMap]
  | cons a l ih =>
    simp only [pmapFlatMap, List.length_append, List.length_cons]
    have ha := hM a List.mem_cons_self
    have hl := ih (fun x hx => f x (List.mem_cons_of_mem a hx))
      (fun x hx => hM x (List.mem_cons_of_mem a hx))
    calc (f a List.mem_cons_self).length +
          (pmapFlatMap l fun x hx => f x (List.mem_cons_of_mem a hx)).length
        ≤ M + l.length * M := Nat.add_le_add ha hl
      _ = (l.length + 1) * M := by ring

private theorem length_pmapFlatMap_eq_zero {α β : Type*} (l : List α) (f : ∀ x ∈ l, List β)
    (h0 : ∀ x (hx : x ∈ l), (f x hx).length = 0) :
    (pmapFlatMap l f).length = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [pmapFlatMap, List.length_append]
    rw [h0 a List.mem_cons_self,
      ih (fun x hx => f x (List.mem_cons_of_mem a hx))
        (fun x hx => h0 x (List.mem_cons_of_mem a hx))]

private theorem sum_map_pmapFlatMap {α β : Type*} (l : List α) (f : ∀ x ∈ l, List β)
    (v : β → ℂ) (g : α → ℂ)
    (hg : ∀ x (hx : x ∈ l), ((f x hx).map v).sum = g x) :
    ((pmapFlatMap l f).map v).sum = (l.map g).sum := by
  induction l with
  | nil => simp [pmapFlatMap]
  | cons a l ih =>
    simp only [pmapFlatMap, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [hg a List.mem_cons_self,
      ih (fun x hx => f x (List.mem_cons_of_mem a hx))
        (fun x hx => hg x (List.mem_cons_of_mem a hx))]

open Hilbert16.ExponentialMonomial in
private theorem sum_map_finRange_mul {n : ℕ} (c : ℂ) (f : Fin n → ℂ)
    {β : Type*} (mk : Fin n → β) (v : β → ℂ)
    (hv : ∀ q : Fin n, v (mk q) = c * f q) :
    (((List.finRange n).map mk).map v).sum = c * ∑ q : Fin n, f q := by
  rw [List.map_map, Fin.sum_univ_def, ← list_sum_map_mul_left]
  apply list_sum_congr
  intro q _
  exact hv q

private theorem fin_sum_get_eq_map_sum {α : Type*} (l : List α) (f : α → ℂ) :
    (∑ q : Fin l.length, f (l.get q)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (∑ q : Fin (l.length + 1), f ((a :: l).get q)) = f a + (l.map f).sum
    rw [Fin.sum_univ_succ]
    exact congrArg (f a + ·) ih

private theorem le_foldr_max_nat {l : List ℕ} {a : ℕ} (ha : a ∈ l) :
    a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · exact Nat.le_max_left a (l.foldr max 0)
    · exact (ih h).trans (Nat.le_max_right x (l.foldr max 0))

/-- Membership in a list built by `pmapFlatMap` is witnessed by one of its blocks. -/
private theorem mem_pmapFlatMap {α β : Type*} (l : List α) (f : ∀ x ∈ l, List β) {b : β}
    (hb : b ∈ pmapFlatMap l f) : ∃ x, ∃ hx : x ∈ l, b ∈ f x hx := by
  induction l with
  | nil => simp [pmapFlatMap] at hb
  | cons a l ih =>
    simp only [pmapFlatMap, List.mem_append] at hb
    rcases hb with hb | hb
    · exact ⟨a, List.mem_cons_self, hb⟩
    · obtain ⟨x, hx, hb⟩ := ih (fun x hx => f x (List.mem_cons_of_mem a hx)) hb
      exact ⟨x, List.mem_cons_of_mem a hx, hb⟩

open Hilbert16.ExponentialMonomial in
/-- The retained source of a symbol term keeps the cutoff rule of its base source: the
source is a supported product of the base source, which copies its mechanism. -/
private theorem mkSymbolSourceItem_rule {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    (B : DifferentiatedPacketBounds A E) (N : ℕ)
    (eta c0 : ℝ) (hEta : 0 ≤ eta) (hc0 : 0 ≤ c0)
    (Hs H : RateThreshold m)
    (hSource : NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData eta c0 Hs)
    (hHB : ∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons)
    (hHS : ∀ e ∈ Hs.comparisons, e ∈ H.comparisons)
    (hHs_loss : ∀ (s : PacketSourceIndex B.toUniformPacketBounds) (z : ℂ),
      z ∈ ((A.test s.member).geometry.room s.sign s.band).domain →
      Hs.Ready (A.test s.member).path z.re → s.term.value z ≠ 0 →
      ((((m * scaleTermExp m N : ℕ) : ℝ) * (Real.log (scaleJetConst F N) + 2) + 1) *
        max 1 B.sourcePrecision⁻¹) *
        (eta * s.term.cost z + c0 + 1) ≤
        (1 - (1 + B.joinReserve) / 2) * s.term.precision * s.term.cost z +
          ((((m * scaleTermExp m N : ℕ) : ℝ) * (Real.log (scaleJetConst F N) + 2) + 1) *
            max 1 B.sourcePrecision⁻¹) * (c0 + 1))
    (a : ι) (sign : Bool) (band : Fin m)
    (u : List (ComplexDerivativeSlot (n + k))) (hN : u.length ≤ N)
    (hwords : ∀ v, v.Sublist u → v ∈ W.derivatives)
    (direction : DefectDirection (n + k))
    (t : ScaleSourceTerm C sign band) (ht : t ∈ scaleSourceTerms sign band m band u)
    (q_b : Fin (B.sources a sign band (.background sign band t.node)
      (Or.inr (Or.inl ⟨t.node, rfl⟩)) t.word
      (hwords t.word (scaleSourceTerms_scope sign band m band le_rfl u t ht).2)
      direction).count) :
    ∀ (c : C.Cutoff) r hr hd hl cos hc,
      (mkSymbolSourceItem B N eta c0 hEta hc0 Hs H hSource hHB hHS hHs_loss a sign band u hN hwords
        direction t ht q_b).source.mechanism = SourceMechanism.cutoff c r hr hd hl cos hc →
      ∃ r' hr' hd' hl' cos' hc',
        ((B.sources a sign band (.background sign band t.node)
          (Or.inr (Or.inl ⟨t.node, rfl⟩)) t.word
          (hwords t.word (scaleSourceTerms_scope sign band m band le_rfl u t ht).2)
          direction).source q_b).mechanism =
          SourceMechanism.cutoff c r' hr' hd' hl' cos' hc' := by
  intro c r hr hd hl cos hc hmech
  let reserve : ℝ := (1 + B.joinReserve) / 2
  let K_loss : ℝ := ((((m * scaleTermExp m N : ℕ) : ℝ) * (Real.log (scaleJetConst F N) + 2) + 1) *
    max 1 B.sourcePrecision⁻¹) * (c0 + 1)
  have hres0 : 0 < reserve := by
    have := B.joinReserve_positive
    change 0 < (1 + B.joinReserve) / 2
    linarith
  have hres1 : reserve ≤ 1 := by
    have := B.joinReserve_lt_one
    change (1 + B.joinReserve) / 2 ≤ 1
    linarith
  let s_idx : PacketSourceIndex B.toUniformPacketBounds :=
    { member := a
      sign := sign
      band := band
      atom := .background sign band t.node
      requested := Or.inr (Or.inl ⟨t.node, rfl⟩)
      word := t.word
      word_requested := hwords t.word (scaleSourceTerms_scope sign band m band le_rfl u t ht).2
      direction := direction
      index := q_b }
  let region := (A.test a).sourceRegion B.threshold sign band (.background sign band t.node : PacketAtom C)
  let original : PacketSource (E a) sign band H :=
    strengthenPacketSource s_idx.term (fun _ hr e he => hr e (hHB e he))
  let s_str := sourceOnUse region original
  have active {z : ℂ} (hv : s_str.value z ≠ 0) : z ∈ s_idx.active :=
    sourceOnUse_active region original hv
  have hf_bound : ∀ z ∈ ((A.test a).geometry.room sign band).domain,
      H.Ready (A.test a).path z.re → s_str.value z ≠ 0 →
      logPlusNorm (scaleSourceCoeff (E a) sign band t z) ≤
        (1 - reserve) * s_str.precision * s_str.cost z + K_loss := by
    intro z' hz' hr' hv'
    exact (scaleSourceCoeff_active_loss B eta c0 hEta hc0 Hs hSource s_idx u N hN hwords ht
      hz' (active hv') (fun e he => hr' e (hHS e he))).trans
      (hHs_loss s_idx z' hz' (fun e he => hr' e (hHS e he)) (active hv').2)
  have hm : (mkSymbolSourceItem B N eta c0 hEta hc0 Hs H hSource hHB hHS hHs_loss a sign band u hN hwords
      direction t ht q_b).source.mechanism = s_str.mechanism :=
    (PacketSource.retainedProduct s_str (scaleSourceCoeff (E a) sign band t) reserve
      hres0 hres1 K_loss hf_bound).choose_spec.1
  rw [hm] at hmech
  exact ⟨r, hr, hd, hl, cos, hc, hmech⟩

/-- Source decompositions of the defects of the owning symbol on the band part of the
request: the symbol is a finite expression in the current scales and the backgrounds (the
triangular flag equations), so the defect of each of its jets is a finite sum of products of
background defects, which the packet decomposes into its supported sources, with smooth
factors of logarithmic size `o(U)` at the active points (loss control at the sources), which
only lower the precision. The sources are given at every threshold containing the packet's and
their own comparisons. Source: 03-separation.tex:174–205; 04-calculus.tex:356–390,403–489. -/
theorem symbolSources_with_retainedOrigins_exists (hdep : i ∉ Set.range F.freeNode) :
    ∀ (BA : BandAtlas (symbolBandData C D i hi slot σ hsource)) (R : PacketRequest m n k b)
      (hR : PrefixTailRequest i 0 R), TailUsesGuarded R →
      ∀ (W : PacketRequest m n k b) (hW : (symbolDemand C i hi R).Refines W)
      (ι : Type) (A : ControlledPacketTests F b W ι)
      (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
      PacketLabelGrowth A E (symbolDemand C i hi R) K →
      ∃ Hs : RateThreshold m, (∀ e ∈ Hs.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∃ (count : ℕ) (prec P reserve : ℝ), 0 < prec ∧ 0 < reserve ∧ reserve < 1 ∧
      prec = reserve * B.sourcePrecision ∧ reserve = (1 + B.joinReserve) / 2 ∧
      ∀ H : RateThreshold m, (∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons) →
        (∀ e ∈ Hs.comparisons, e ∈ H.comparisons) →
        ∃ sources : ∀ a sign (j : Fin m) α, (bandPart i 0 R).RequestedMainLabel sign ⟨j.castSucc, α⟩ →
            ∀ word ∈ (bandPart i 0 R).derivatives, ∀ direction,
              TailSourcesOn (symbolEval C D i hi slot σ hsource BA R hR W hW (A.test a) (E a))
                sign j α word direction H,
          (∀ a sign j α ha word hw direction,
            (sources a sign j α ha word hw direction).count ≤ count) ∧
          (∀ a sign j α ha word hw direction q,
            prec ≤ ((sources a sign j α ha word hw direction).source q).precision) ∧
          (∀ a sign j α ha word hw direction q,
            ((sources a sign j α ha word hw direction).source q).prefactor ≤ P) ∧
          (∀ a sign j α ha word hw direction q,
            prec ≤ ((sources a sign j α ha word hw direction).source q).costLower) ∧
          (∀ a sign j α ha word hw direction q,
            ((sources a sign j α ha word hw direction).source q).mechanism.joinIndex = none →
            ∃ s : PacketSourceIndex B.toUniformPacketBounds, s.term.mechanism.joinIndex = none ∧
              s.member = a ∧ s.sign = sign ∧ s.band = j ∧
              ∀ z ∈ ((A.test a).geometry.room sign j).domain, H.Ready (A.test a).path z.re →
                ((sources a sign j α ha word hw direction).source q).value z ≠ 0 →
                  z ∈ s.active ∧
                    ((sources a sign j α ha word hw direction).source q).cost z = s.term.cost z) ∧
          (∀ a sign j α ha word hw direction q (j' : Fin m),
            ((sources a sign j α ha word hw direction).source q).mechanism.joinIndex = some j' →
            ∃ s : PacketSourceIndex B.toUniformPacketBounds, s.term.mechanism.joinIndex = some j' ∧
              s.member = a ∧ s.sign = sign ∧ s.band = j ∧
              (∀ z ∈ ((A.test a).geometry.room sign j).domain, H.Ready (A.test a).path z.re →
                ((sources a sign j α ha word hw direction).source q).value z ≠ 0 →
                  z ∈ s.active) ∧
              B.joinReserve * (s.term.precision * s.term.costLower) ≤
                reserve * (((sources a sign j α ha word hw direction).source q).precision *
                  ((sources a sign j α ha word hw direction).source q).costLower)) ∧
          (∀ a sign j α ha word hw direction q (c : C.Cutoff) r hr hd hl cos hc,
            ((sources a sign j α ha word hw direction).source q).mechanism =
              SourceMechanism.cutoff c r hr hd hl cos hc →
            ∃ s : PacketSourceIndex B.toUniformPacketBounds,
              (∃ r' hr' hd' hl' cos' hc', s.term.mechanism = SourceMechanism.cutoff c r' hr' hd' hl' cos' hc') ∧
              s.member = a ∧ s.sign = sign ∧ s.band = j ∧
              ∀ z ∈ ((A.test a).geometry.room sign j).domain, H.Ready (A.test a).path z.re →
                ((sources a sign j α ha word hw direction).source q).value z ≠ 0 →
                  z ∈ s.active ∧
                    ((sources a sign j α ha word hw direction).source q).cost z = s.term.cost z) ∧
          (∀ a sign j α ha word hw direction q,
            PacketSourceRetainedOrigin B a sign j H reserve
              ((sources a sign j α ha word hw direction).source q)) := by
  have _ := hdep
  intro BA R hR _ W hW ι A E B _ _
  have orig (a : ι) := (A.test a).ownerRegion_onTail_subset
    (symbolEval C D i hi slot σ hsource BA R hR W hW (A.test a) (E a)).room
  open Hilbert16.ExponentialMonomial in
  let N : ℕ := wordBound R + 1
  set reserve : ℝ := (1 + B.joinReserve) / 2 with hres_def
  have hres0 : 0 < reserve := by have := B.joinReserve_positive; linarith
  have hres1 : reserve < 1 := by have := B.joinReserve_lt_one; linarith
  set M0 : ℝ :=
    ((((m * scaleTermExp m N : ℕ) : ℝ) * (Real.log (scaleJetConst F N) + 2) + 1) *
      max 1 B.sourcePrecision⁻¹)
  have hM0 : 1 ≤ M0 := by
    have hlog0 : 0 ≤ Real.log (scaleJetConst F N) := Real.log_nonneg (one_le_scaleJetConst F N)
    have h0 : 0 ≤ ((m * scaleTermExp m N : ℕ) : ℝ) * (Real.log (scaleJetConst F N) + 2) := by
      positivity
    have h1 : 1 ≤ ((m * scaleTermExp m N : ℕ) : ℝ) * (Real.log (scaleJetConst F N) + 2) + 1 := by
      linarith
    have h2 : 1 ≤ max (1 : ℝ) B.sourcePrecision⁻¹ := le_max_left 1 _
    exact one_le_mul_of_one_le_of_one_le h1 h2
  obtain ⟨eta0, c0, hEta0, hc0, Hs, hHs_expr, _, hB0, hHs_loss⟩ :=
    retainedFactorNumericalThreshold B reserve hres0 hres1 M0 hM0
  let K_loss : ℝ := M0 * (c0 + 1)
  let prec : ℝ := reserve * B.sourcePrecision
  have hprec : 0 < prec := mul_pos hres0 B.sourcePrecision_positive
  let P : ℝ := B.constant * Real.exp K_loss
  let maxTerms : ℕ :=
    (([true, false].flatMap fun s =>
      (bandPart i 0 R).derivatives.toList.map fun w =>
        (scaleSourceTerms (C := C) s i m i (w ++ [slot])).length)).foldr max 0
  let count : ℕ := maxTerms * B.sourceCount
  have hlen : ∀ word ∈ (bandPart i 0 R).derivatives, (word ++ [slot]).length ≤ N := by
    intro word hw
    have h1 : word.length ≤ wordBound R := Finset.le_sup (f := List.length) hw
    simp only [List.length_append, List.length_singleton, N]
    omega
  have hwordW : ∀ word ∈ (bandPart i 0 R).derivatives, ∀ v, v.Sublist (word ++ [slot]) →
      v ∈ W.derivatives := by
    intro word hw v hv
    have h1 := hlen word hw
    have h2 := hv.length_le
    exact hW.2.2.1 (mem_jetWords.mpr (by omega))
  refine ⟨Hs, hHs_expr, count, prec, P, reserve, hprec, hres0, hres1, rfl, hres_def, ?_⟩
  intro H hHB hHS
  let itemList : ∀ a sign (j : Fin m) (α : Space j.val)
      (word : List (ComplexDerivativeSlot (n + k))),
      word ∈ (bandPart i 0 R).derivatives → DefectDirection (n + k) →
      List (SymbolSourceItem B a sign j H prec P reserve) :=
    fun a sign j α word hw direction =>
      letI : Decidable ((⟨j.castSucc, α⟩ : PacketLabel m) = ⟨i.castSucc, 0⟩) := Classical.dec _
      if (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨i.castSucc, 0⟩ then
        pmapFlatMap (scaleSourceTerms sign j m j (word ++ [slot])) fun t ht =>
          (List.finRange (B.sources a sign j (.background sign j t.node)
            (Or.inr (Or.inl ⟨t.node, rfl⟩)) t.word
            (hwordW word hw t.word (scaleSourceTerms_scope sign j m j le_rfl (word ++ [slot]) t ht).2)
            direction).count).map fun q_b =>
              mkSymbolSourceItem B N eta0 c0 hEta0.le hc0 Hs H hB0 hHB hHS hHs_loss a sign j (word ++ [slot])
                (hlen word hw) (hwordW word hw) direction t ht q_b
      else []
  -- every item of the list keeps the cutoff rule of its base source
  have hitem_rule : ∀ a sign (j : Fin m) (α : Space j.val)
      (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ (bandPart i 0 R).derivatives)
      (direction : DefectDirection (n + k)) (x : SymbolSourceItem B a sign j H prec P reserve),
      x ∈ itemList a sign j α word hw direction →
      ∀ (c : C.Cutoff) r hr hd hl cos hc,
        x.source.mechanism = SourceMechanism.cutoff c r hr hd hl cos hc →
        ∃ r' hr' hd' hl' cos' hc',
          x.base.term.mechanism = SourceMechanism.cutoff c r' hr' hd' hl' cos' hc' := by
    intro a sign j α word hw direction x hx
    dsimp only [itemList] at hx
    split_ifs at hx with hlab
    · obtain ⟨t, ht, hx⟩ := mem_pmapFlatMap _ _ hx
      obtain ⟨q_b, _, rfl⟩ := List.mem_map.mp hx
      exact mkSymbolSourceItem_rule B N eta0 c0 hEta0.le hc0 Hs H hB0 hHB hHS hHs_loss a sign j (word ++ [slot])
        (hlen word hw) (hwordW word hw) direction t ht q_b
    · simp at hx
  let sources : ∀ a sign (j : Fin m) α, (bandPart i 0 R).RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      ∀ word ∈ (bandPart i 0 R).derivatives, ∀ direction,
        TailSourcesOn (symbolEval C D i hi slot σ hsource BA R hR W hW (A.test a) (E a))
          sign j α word direction H :=
    fun a sign j α ha word hw direction =>
      { count := (itemList a sign j α word hw direction).length
        cutoff := fun _ c => ⟨(E a).cutoffDomain c, (E a).cutoff c⟩
        source := fun q => ((itemList a sign j α word hw direction).get q).source
        domain := fun _ hz => symbolEval_covers C D i hi slot σ hsource BA R hR W hW
          (A.test a) (E a) (PacketTest.mainDemandAt_mono (orig a) hz.2)
        exact_sum := by
          intro z point
          have below := orig a sign j .band point.1.1
          have hz : z ∈ ((A.test a).geometry.room sign j).domain := below.1
          have hr : H.Ready (A.test a).path z.re := point.1.2.2
          have spec := symbolEval_spec C D i hi slot σ hsource BA R hR W hW (A.test a) (E a)
          rw [fin_sum_get_eq_map_sum (itemList a sign j α word hw direction)
            (fun item => item.source.value z)]
          dsimp only [itemList]
          split_ifs with hlab
          · have hj : j = i := Fin.castSucc_injective _ (congrArg Sigma.fst hlab)
            subst hj
            have hraw_eq : liftedDefect
                ((symbolEval C D j hi slot σ hsource BA R hR W hW (A.test a) (E a)).raw sign ⟨j.castSucc, α⟩)
                word direction z =
                liftedDefect (owningDerivativeEvaluation (E a) sign j slot) word direction z := by
              rw [hlab]
              exact liftedDefect_congr_sym (fun w z' => congrFun (spec.2.1 sign w) z')
                word direction z
            rw [hraw_eq, owningDerivative_liftedDefect_eq (E a) sign j slot word direction hz]
            symm
            refine sum_map_pmapFlatMap (scaleSourceTerms sign j m j (word ++ [slot])) _
              (fun item : SymbolSourceItem B a sign j H prec P reserve => item.source.value z)
              (fun t => scaleSourceCoeff (E a) sign j t z *
                liftedDefect ((E a).background sign j t.node) t.word direction z)
              fun t ht => ?_
            have hBready : B.threshold.Ready (A.test a).path z.re :=
              fun e he => hr e (hHB e he)
            have here : z ∈ (A.test a).sourceRegion B.threshold sign j
                (.background sign j t.node : PacketAtom C) :=
              ⟨⟨below, (sub_le_sub_left hW.2.2.2.2.2.2.2.2.2.2.1
                (A.test a).workingAnchor).trans point.1.2.1, hBready⟩, trivial⟩
            let S_base := B.sources a sign j (.background sign j t.node)
              (Or.inr (Or.inl ⟨t.node, rfl⟩)) t.word
              (hwordW word hw t.word
                (scaleSourceTerms_scope sign j m j le_rfl (word ++ [slot]) t ht).2)
              direction
            rw [sum_map_finRange_mul (scaleSourceCoeff (E a) sign j t z)
              (fun q_b => (S_base.source q_b).value z) _
              (fun item : SymbolSourceItem B a sign j H prec P reserve => item.source.value z)
              (fun q_b => mkSymbolSourceItem_value B N eta0 c0 hEta0.le hc0 Hs H hB0 hHB hHS hHs_loss a sign j
                (word ++ [slot]) (hlen word hw) (hwordW word hw) direction t ht q_b z here),
              ← S_base.exact_sum z here]
            rfl
          · simp only [List.map_nil, List.sum_nil]
            exact liftedDefect_zeroJet_sym _ (fun w z' => spec.2.2 sign _ hlab w z')
              word direction z
        root_count := by
          intro hj0
          dsimp only [itemList]
          split_ifs with hlab
          · refine length_pmapFlatMap_eq_zero _ _ fun t ht => ?_
            rw [List.length_map, List.length_finRange]
            exact (B.sources a sign j (.background sign j t.node)
              (Or.inr (Or.inl ⟨t.node, rfl⟩)) t.word
              (hwordW word hw t.word
                (scaleSourceTerms_scope sign j m j le_rfl (word ++ [slot]) t ht).2)
              direction).root_count hj0
          · rfl }
  refine ⟨sources, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a sign j α ha word hw direction
    dsimp only [sources, itemList]
    split_ifs with hlab
    · have hj : j = i := Fin.castSucc_injective _ (congrArg Sigma.fst hlab)
      subst hj
      refine (length_pmapFlatMap_le_mul _ _ B.sourceCount fun t ht => ?_).trans ?_
      · rw [List.length_map, List.length_finRange]
        exact B.source_count a sign j (.background sign j t.node) _ t.word _ direction
      · have hsign_mem : sign ∈ [true, false] := by cases sign <;> simp
        have hmem : (scaleSourceTerms (C := C) sign j m j (word ++ [slot])).length ∈
            ([true, false].flatMap fun s =>
              (bandPart j 0 R).derivatives.toList.map fun w =>
                (scaleSourceTerms (C := C) s j m j (w ++ [slot])).length) :=
          List.mem_flatMap.mpr ⟨sign, hsign_mem,
            List.mem_map.mpr ⟨word, Finset.mem_toList.mpr hw, rfl⟩⟩
        exact Nat.mul_le_mul_right B.sourceCount (le_foldr_max_nat hmem)
    · exact Nat.zero_le count
  · intro a sign j α ha word hw direction q
    exact ((itemList a sign j α word hw direction).get q).precision_le
  · intro a sign j α ha word hw direction q
    exact ((itemList a sign j α word hw direction).get q).prefactor_le
  · intro a sign j α ha word hw direction q
    exact ((itemList a sign j α word hw direction).get q).costLower_le
  · intro a sign j α ha word hw direction q hnone
    let item := (itemList a sign j α word hw direction).get q
    have hcert := item.cutoff_cert hnone
    exact ⟨item.base, hcert.1, item.base_member, item.base_sign, item.base_band, hcert.2⟩
  · intro a sign j α ha word hw direction q j' hj'
    let item := (itemList a sign j α word hw direction).get q
    have hcert := item.join_cert j' hj'
    exact ⟨item.base, hcert.1, item.base_member, item.base_sign, item.base_band,
      hcert.2.1, hcert.2.2⟩
  · intro a sign j α ha word hw direction q c r hr hd hl cos hc hmech
    let item := (itemList a sign j α word hw direction).get q
    have hmech' : item.source.mechanism = SourceMechanism.cutoff c r hr hd hl cos hc := hmech
    have hrule := hitem_rule a sign j α word hw direction item (List.get_mem _ q)
      c r hr hd hl cos hc hmech'
    have hnone : item.source.mechanism.joinIndex = none := by
      simp [hmech', SourceMechanism.joinIndex]
    have hcert := item.cutoff_cert hnone
    exact ⟨item.base, hrule, item.base_member, item.base_sign, item.base_band, hcert.2⟩
  · intro a sign j α ha word hw direction q
    let item := (itemList a sign j α word hw direction).get q
    exact ⟨item.base, item.base_member, item.base_sign, item.base_band,
      item.mechanism_heq, item.cost_eq, item.precision_eq, item.costLower_eq, item.active_subset⟩

/-- Forgetting the retained origins gives the original source existence statement. -/
theorem symbolSources_exists (hdep : i ∉ Set.range F.freeNode) :
    ∀ (BA : BandAtlas (symbolBandData C D i hi slot σ hsource)) (R : PacketRequest m n k b)
      (hR : PrefixTailRequest i 0 R), TailUsesGuarded R →
      ∀ (W : PacketRequest m n k b) (hW : (symbolDemand C i hi R).Refines W)
      (ι : Type) (A : ControlledPacketTests F b W ι)
      (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
      PacketLabelGrowth A E (symbolDemand C i hi R) K →
      ∃ Hs : RateThreshold m, (∀ e ∈ Hs.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∃ (count : ℕ) (prec P reserve : ℝ), 0 < prec ∧ 0 < reserve ∧ reserve < 1 ∧
      ∀ H : RateThreshold m, (∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons) →
        (∀ e ∈ Hs.comparisons, e ∈ H.comparisons) →
        ∃ sources : ∀ a sign (j : Fin m) α, (bandPart i 0 R).RequestedMainLabel sign ⟨j.castSucc, α⟩ →
            ∀ word ∈ (bandPart i 0 R).derivatives, ∀ direction,
              TailSourcesOn (symbolEval C D i hi slot σ hsource BA R hR W hW (A.test a) (E a))
                sign j α word direction H,
          (∀ a sign j α ha word hw direction,
            (sources a sign j α ha word hw direction).count ≤ count) ∧
          (∀ a sign j α ha word hw direction q,
            prec ≤ ((sources a sign j α ha word hw direction).source q).precision) ∧
          (∀ a sign j α ha word hw direction q,
            ((sources a sign j α ha word hw direction).source q).prefactor ≤ P) ∧
          (∀ a sign j α ha word hw direction q,
            prec ≤ ((sources a sign j α ha word hw direction).source q).costLower) ∧
          (∀ a sign j α ha word hw direction q,
            ((sources a sign j α ha word hw direction).source q).mechanism.joinIndex = none →
            ∃ s : PacketSourceIndex B.toUniformPacketBounds, s.term.mechanism.joinIndex = none ∧
              s.member = a ∧ s.sign = sign ∧ s.band = j ∧
              ∀ z ∈ ((A.test a).geometry.room sign j).domain, H.Ready (A.test a).path z.re →
                ((sources a sign j α ha word hw direction).source q).value z ≠ 0 →
                  z ∈ s.active ∧
                    ((sources a sign j α ha word hw direction).source q).cost z = s.term.cost z) ∧
          (∀ a sign j α ha word hw direction q (j' : Fin m),
            ((sources a sign j α ha word hw direction).source q).mechanism.joinIndex = some j' →
            ∃ s : PacketSourceIndex B.toUniformPacketBounds, s.term.mechanism.joinIndex = some j' ∧
              s.member = a ∧ s.sign = sign ∧ s.band = j ∧
              (∀ z ∈ ((A.test a).geometry.room sign j).domain, H.Ready (A.test a).path z.re →
                ((sources a sign j α ha word hw direction).source q).value z ≠ 0 →
                  z ∈ s.active) ∧
              B.joinReserve * (s.term.precision * s.term.costLower) ≤
                reserve * (((sources a sign j α ha word hw direction).source q).precision *
                  ((sources a sign j α ha word hw direction).source q).costLower)) ∧
          (∀ a sign j α ha word hw direction q (c : C.Cutoff) r hr hd hl cos hc,
            ((sources a sign j α ha word hw direction).source q).mechanism =
              SourceMechanism.cutoff c r hr hd hl cos hc →
            ∃ s : PacketSourceIndex B.toUniformPacketBounds,
              (∃ r' hr' hd' hl' cos' hc', s.term.mechanism = SourceMechanism.cutoff c r' hr' hd' hl' cos' hc') ∧
              s.member = a ∧ s.sign = sign ∧ s.band = j ∧
              ∀ z ∈ ((A.test a).geometry.room sign j).domain, H.Ready (A.test a).path z.re →
                ((sources a sign j α ha word hw direction).source q).value z ≠ 0 →
                  z ∈ s.active ∧
                    ((sources a sign j α ha word hw direction).source q).cost z = s.term.cost z) := by
  intro BA R hR hG W hW ι A E B K hK
  obtain ⟨Hs, hHs, count, prec, P, reserve, hprec, hres0, hres1, hcommon, hreserve, hsrc⟩ :=
    symbolSources_with_retainedOrigins_exists C D i hi slot σ hsource hdep BA R hR hG W hW ι A E B K hK
  refine ⟨Hs, hHs, count, prec, P, reserve, hprec, hres0, hres1, ?_⟩
  intro H hHB hHS
  obtain ⟨sources, hcount, hprecs, hpref, hcost, hbase, hjoin, hrule, horigins⟩ := hsrc H hHB hHS
  exact ⟨sources, hcount, hprecs, hpref, hcost, hbase, hjoin, hrule⟩

open Hilbert16.ExponentialMonomial in
/-- Label bounds of the owning symbol along every family with the packet's
differentiated bounds: growth, safe columns, sources pulled back from the
logarithms' defects, and losses at the packet's loss controls.
Source: 03-separation.tex:91–205; 04-calculus.tex:101–127,356–390,403–489. -/
theorem symbolLabelBounds_with_retainedOrigins_exists (hdep : i ∉ Set.range F.freeNode) :
    ∀ (BA : BandAtlas (symbolBandData C D i hi slot σ hsource)) (R : PacketRequest m n k b)
      (hR : PrefixTailRequest i 0 R), TailUsesGuarded R →
      ∀ (W : PacketRequest m n k b) (hW : (symbolDemand C i hi R).Refines W)
      (ι : Type) (A : ControlledPacketTests F b W ι)
      (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
      PacketLabelGrowth A E (symbolDemand C i hi R) K →
        Nonempty {TB : TailLabelBoundsOn (bandPart i 0 R) BA.atlas A E B
          (fun a => symbolEval C D i hi slot σ hsource BA R hR W hW (A.test a) (E a)) //
            TailLabelBoundsRetainedOrigins B TB} := by
  intro BA R hR hG W hW ι A E B K hK
  have orig (a : ι) := (A.test a).ownerRegion_onTail_subset
    (symbolEval C D i hi slot σ hsource BA R hR W hW (A.test a) (E a)).room
  obtain ⟨Hs, hHs, count, prec, P, reserve, hprec, hres0, hres1, hcommon, hreserve, hsrc⟩ :=
    symbolSources_with_retainedOrigins_exists C D i hi slot σ hsource hdep BA R hR hG W hW ι A E B K hK
  obtain ⟨H₀, hH₀, hg⟩ := hK
  set N := symbolJetConst F (wordBound R) with hNdef
  set κ := Real.log (scaleJetConst F (wordBound R + 1)) with hκdef
  have hN1 : 1 ≤ N := symbolJetConst_one_le F _
  have hκ0 : 0 ≤ κ := Real.log_nonneg (one_le_scaleJetConst F _)
  have hK0 : 0 ≤ |K| := abs_nonneg K
  have hBc0 : 0 ≤ |B.constant| := abs_nonneg _
  set cG := N * (κ + 2 * |K| + 3)
  set cS := N * (κ + |B.constant| + 2)
  set c := max 1 (max P (max cG cS))
  have hc1 : 1 ≤ c := le_max_left _ _
  have hcP : P ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcG : cG ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hcS : cS ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  set H : RateThreshold m := ⟨(displayedGrowthThreshold A).comparisons ++ H₀.comparisons ++
    B.threshold.comparisons ++ Hs.comparisons⟩ with hHdef
  have hHB : ∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons := fun e he =>
    List.mem_append_left _ (List.mem_append_right _ he)
  have hHS : ∀ e ∈ Hs.comparisons, e ∈ H.comparisons := fun e he => List.mem_append_right _ he
  obtain ⟨sources, hcount, hprecs, hpref, hcost, hbase, hjoin, hrule, horigins⟩ := hsrc H hHB hHS
  have hr₁ : ∀ a u, H.Ready (A.test a).path u → (displayedGrowthThreshold A).Ready (A.test a).path u :=
    fun a u hr e he => hr e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he)))
  have hr₂ : ∀ a u, H.Ready (A.test a).path u → H₀.Ready (A.test a).path u :=
    fun a u hr e he => hr e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))
  have hr₃ : ∀ a u, H.Ready (A.test a).path u → B.threshold.Ready (A.test a).path u :=
    fun a u hr e he => hr e (hHB e he)
  have hzero : logPlusNorm (0 : ℂ) = 0 := by unfold logPlusNorm; simp
  -- requested background labels and words
  have back : R.backstep ≤ W.backstep := hW.2.2.2.2.2.2.2.2.2.2.1
  have hreqS : ∀ sign l, RequestedBackgroundLabel (symbolDemand C i hi R) sign i 0 l :=
    fun sign l => ⟨_, symbolRootBackground C i hi R sign l, rfl, rfl, rfl, Or.inl rfl⟩
  have hreqW : ∀ sign l, RequestedBackgroundLabel W sign i 0 l :=
    fun sign l => ⟨_, hW.2.2.2.1 _ (symbolRootBackground C i hi R sign l), rfl, rfl, rfl, Or.inl rfl⟩
  have hlen : ∀ word ∈ (bandPart i 0 R).derivatives, word.length ≤ wordBound R :=
    fun word hw => Finset.le_sup (f := List.length) hw
  have hwordS : ∀ word ∈ (bandPart i 0 R).derivatives, ∀ v, v.Sublist (word ++ [slot]) →
      v ∈ (symbolDemand C i hi R).derivatives := by
    intro word hw v hv
    have h1 := hlen word hw
    have h2 := hv.length_le
    simp only [List.length_append, List.length_singleton] at h2
    exact mem_jetWords.mpr (by omega)
  have hwordW : ∀ word ∈ (bandPart i 0 R).derivatives, ∀ v, v.Sublist (word ++ [slot]) →
      v ∈ W.derivatives := fun word hw v hv => hW.2.2.1 (hwordS word hw v hv)
  -- the root label carries the symbol, every other label vanishes
  have hsplit : ∀ a sign (j : Fin m) (α : Space j.val) word z (b : ℝ), 0 ≤ b →
      (j = i → α = 0 → logPlusNorm ((owningDerivativeEvaluation (E a) sign i slot).jet word z) ≤ b) →
      logPlusNorm (((symbolEval C D i hi slot σ hsource BA R hR W hW (A.test a) (E a)).raw sign
        ⟨j.castSucc, α⟩).jet word z) ≤ b := by
    intro a sign j α word z b hb h
    have spec := symbolEval_spec C D i hi slot σ hsource BA R hR W hW (A.test a) (E a)
    by_cases hlab : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨i.castSucc, 0⟩
    · have hj : j = i := Fin.castSucc_injective _ (congrArg Sigma.fst hlab)
      subst hj
      have hα : α = 0 := eq_of_heq (Sigma.mk.inj_iff.mp hlab).2
      rw [hlab, congrFun (spec.2.1 sign word) z]
      exact h rfl hα
    · rw [spec.2.2 sign _ hlab word z, hzero]
      exact hb
  -- growth below the side
  have hgrowth : ∀ a sign (j : Fin m) α word, word ∈ (bandPart i 0 R).derivatives →
      ∀ z ∈ ((A.test a).geometry.room sign j).belowSide,
      (A.test a).workingAnchor - R.backstep ≤ z.re → H.Ready (A.test a).path z.re →
      logPlusNorm (((symbolEval C D i hi slot σ hsource BA R hR W hW (A.test a) (E a)).raw sign
        ⟨j.castSucc, α⟩).jet word z) ≤
        c * (((A.test a).geometry.determination sign j).scale j z).re +
          c * (A.test a).path.enteringExceptional j := by
    intro a sign j α word hw z hz start hr
    have hY1 := (displayedGrowth_point A a hz (hr₁ a _ hr)).1
    have he0 := enteringExceptional_nonneg' (A.test a).path j
    refine hsplit a sign j α word z _ (by positivity) (fun hj _ => ?_)
    subst hj
    set Y := (((A.test a).geometry.determination sign j).scale j z).re
    set e := (A.test a).path.enteringExceptional j
    have hG' : 0 ≤ |K| * Y + |K| * e := by positivity
    have hb := owningSymbol_logPlusNorm_le A E a sign j slot word (wordBound R) (hlen word hw)
      hz (hr₁ a _ hr) hG' (fun l v hv => by
        have h := hg.background_raw_growth a sign j 0 l (hreqS sign l) v (hwordS word hw v hv)
          z hz ⟨(sub_le_sub_left back _).trans start, hr₂ a _ hr⟩
          (symbolRootBackground_used C j hi R (A.test a) sign l hz)
        have h1 : K * Y ≤ |K| * Y := mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)
        have h2 : K * e ≤ |K| * e := mul_le_mul_of_nonneg_right (le_abs_self K) he0
        linarith)
    refine hb.trans ?_
    have hinner : κ + (|K| * Y + |K| * e) + Y + 1 ≤ (κ + 2 * |K| + 3) * Y + (κ + 2 * |K| + 3) * e := by
      have h1 : κ ≤ κ * Y := le_mul_of_one_le_right hκ0 hY1
      have h2 : 0 ≤ (κ + |K| + 3) * e := by positivity
      nlinarith
    calc N * (κ + (|K| * Y + |K| * e) + Y + 1) ≤ N * ((κ + 2 * |K| + 3) * Y + (κ + 2 * |K| + 3) * e) :=
          mul_le_mul_of_nonneg_left hinner (by linarith)
      _ = cG * Y + cG * e := by ring
      _ ≤ c * Y + c * e := by
          have := mul_le_mul_of_nonneg_right hcG (by linarith : (0 : ℝ) ≤ Y)
          have := mul_le_mul_of_nonneg_right hcG he0
          linarith
  -- growth at a safe column (no entering term), from the column's background bounds
  have hsafe_point : ∀ a sign word, word ∈ (bandPart i 0 R).derivatives →
      ∀ z ∈ ((A.test a).geometry.room sign i).belowSide, H.Ready (A.test a).path z.re →
      (∀ l v, v.Sublist (word ++ [slot]) →
        logPlusNorm (((E a).backgroundRaw l sign ⟨i.castSucc, 0⟩).jet v z) ≤
          B.constant * (((A.test a).geometry.determination sign i).scale i z).re) →
      logPlusNorm ((owningDerivativeEvaluation (E a) sign i slot).jet word z) ≤
        c * (((A.test a).geometry.determination sign i).scale i z).re := by
    intro a sign word hw z hz hr hbg
    have hY1 := (displayedGrowth_point A a hz (hr₁ a _ hr)).1
    set Y := (((A.test a).geometry.determination sign i).scale i z).re
    have hG' : 0 ≤ |B.constant| * Y := by positivity
    have hb := owningSymbol_logPlusNorm_le A E a sign i slot word (wordBound R) (hlen word hw)
      hz (hr₁ a _ hr) hG' (fun l v hv => (hbg l v hv).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)))
    refine hb.trans ?_
    have hinner : κ + |B.constant| * Y + Y + 1 ≤ (κ + |B.constant| + 2) * Y := by
      have h1 : κ ≤ κ * Y := le_mul_of_one_le_right hκ0 hY1
      nlinarith
    calc N * (κ + |B.constant| * Y + Y + 1) ≤ N * ((κ + |B.constant| + 2) * Y) :=
          mul_le_mul_of_nonneg_left hinner (by linarith)
      _ = cS * Y := by ring
      _ ≤ c * Y := mul_le_mul_of_nonneg_right hcS (by linarith)
  -- losses: background and scale bounds `V` give `2 N V + N κ`
  have hloss_point : ∀ a sign word, word ∈ (bandPart i 0 R).derivatives →
      ∀ z ∈ ((A.test a).geometry.room sign i).domain, ∀ V : ℝ, 0 ≤ V →
      (∀ l v, v.Sublist (word ++ [slot]) →
        logPlusNorm (((E a).backgroundRaw l sign ⟨i.castSucc, 0⟩).jet v z) ≤ V) →
      (∀ l, i ≤ l → logPlusNorm (((A.test a).geometry.determination sign i).scale l z) ≤ V) →
      logPlusNorm ((owningDerivativeEvaluation (E a) sign i slot).jet word z) ≤
        (2 * N) * V + N * κ := by
    intro a sign word hw z hz V hV hbg hsc
    have hb := owningSymbol_logPlusNorm_core (E a) sign i slot word (wordBound R) (hlen word hw)
      hz hV hV hbg (fun l hl => norm_le_exp_of_logPlusNorm (hsc l hl))
    calc _ ≤ N * (κ + V + V) := hb
      _ = (2 * N) * V + N * κ := by ring
  refine ⟨⟨{
    constant := c
    constant_positive := by linarith
    threshold := H
    threshold_expressions := ?_
    threshold_base := hHB
    cap_control := by
      intro i j k hij hjk leading free ε hε
      obtain ⟨U, hU⟩ := A.cap_control i j k hij hjk leading free ε hε
      exact ⟨U, fun q u hu hs => hU q u hu ((sub_le_sub_left back _).trans hs)⟩
    coverage := fun a _ _ _ _ used => symbolEval_covers C D i hi slot σ hsource
      BA R hR W hW (A.test a) (E a) used
    growth := fun a sign j α word hw z hz =>
      hgrowth a sign j α word hw z (orig a sign j .band hz.1.1) hz.1.2.1 hz.1.2.2
    side_growth := ?_
    safe_columns := ?_
    sourceCount := count
    sourcePrecision := prec
    sourcePrecision_positive := hprec
    sources := sources
    source_count := hcount
    source_precision := hprecs
    source_prefactor := fun a sign j α ha word hw direction q => (hpref a sign j α ha word hw direction q).trans hcP
    source_cost := hcost
    lossFactor := 2 * N
    lossFactor_nonnegative := by linarith
    lossOffset := N * κ
    lossOffset_nonnegative := by positivity
    losses := ?_
    join_losses := ?_ }, ?_⟩⟩
  · intro e he
    simp only [hHdef, List.mem_append] at he
    rcases he with ((he | he) | he) | he
    · exact displayedGrowthThreshold_expressions A e he
    · exact hH₀ e he
    · exact B.threshold_expressions e he
    · exact hHs e he
  · intro a sign j α word hw z hall _
    have hz : z ∈ ((A.test a).geometry.room sign j).fringe := orig a sign j .fringe hall.1
    have hr : H.Ready (A.test a).path z.re := hall.2.2
    have hzb := BandRoom.fringe_subset_belowSide _ hz
    have hY1 := (displayedGrowth_point A a hzb (hr₁ a _ hr)).1
    refine hsplit a sign j α word z _ (by positivity) (fun hj _ => ?_)
    subst hj
    set Y := (((A.test a).geometry.determination sign j).scale j z).re
    have hG' : 0 ≤ |K| * Y := by positivity
    have hb := owningSymbol_logPlusNorm_le A E a sign j slot word (wordBound R) (hlen word hw)
      hzb (hr₁ a _ hr) hG' (fun l v hv => by
        have h := hg.background_raw_side a sign j 0 l (hreqS sign l) v (hwordS word hw v hv)
          z hz ⟨(sub_le_sub_left back _).trans hall.2.1, hr₂ a _ hr⟩
          (symbolRootBackground_used C j hi R (A.test a) sign l hzb)
        have h1 : K * Y ≤ |K| * Y := mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)
        linarith)
    refine hb.trans ?_
    have hinner : κ + |K| * Y + Y + 1 ≤ (κ + 2 * |K| + 3) * Y := by
      have h1 : κ ≤ κ * Y := le_mul_of_one_le_right hκ0 hY1
      nlinarith
    calc N * (κ + |K| * Y + Y + 1) ≤ N * ((κ + 2 * |K| + 3) * Y) :=
          mul_le_mul_of_nonneg_left hinner (by linarith)
      _ = cG * Y := by ring
      _ ≤ c * Y := mul_le_mul_of_nonneg_right hcG (by linarith)
  · intro a u hu sign j α word hw z hall column
    have hz : z ∈ ((A.test a).geometry.room sign j).belowSide := orig a sign j .band hall.1.1
    have hr : H.Ready (A.test a).path z.re := hall.1.2.2
    have hY1 := (displayedGrowth_point A a hz (hr₁ a _ hr)).1
    refine hsplit a sign j α word z _ (by positivity) (fun hj _ => ?_)
    subst hj
    exact hsafe_point a sign word hw z hz hr (fun l v hv =>
      columnPoint_background hu sign j 0 l (hreqW sign l) v (hwordW word hw v hv) hz
        ⟨(sub_le_sub_left back _).trans hall.1.2.1, hr₃ a _ hr⟩
        (symbolRootBackground_prepared C j hi hW (A.test a) sign l hz) column)
  · intro eta c0 hEta hc0 a sign j z U hz hL hScales sign' α hα word hw hzL
    have hV0 : 0 ≤ eta * U + c0 := by
      have h := hScales sign j j le_rfl hz
      have := logPlusNorm_nonneg (((A.test a).geometry.determination sign j).scale j z)
      have := abs_nonneg (((A.test a).geometry.determination sign j).scale j z).re
      linarith
    obtain ⟨jα, α'⟩ := α
    have hband : jα.val = i.val := bandPart_label_level hα.requestedMainLabel
    have hjα : jα = (i.castSucc : Fin (m + 1)) := Fin.ext (by simp [hband])
    subst hjα
    refine hsplit a sign' i α' word z _ (by positivity) (fun _ hα0 => ?_)
    have spec := symbolEval_spec C D i hi slot σ hsource BA R hR W hW (A.test a) (E a)
    subst hα0
    have hzi : z ∈ ((A.test a).geometry.room sign' i).domain := by
      have h := TailEvalOn.mem_room_of_mem_lossDomain (α := ⟨i.castSucc, 0⟩) (by simp) hzL
      exact h
    have below : z ∈ ((A.test a).geometry.room sign' i).belowSide := by
      unfold TailEvalOn.lossDomain at hzL
      rw [dif_pos (show i.castSucc.val < m from i.isLt)] at hzL
      exact hzL.1
    exact hloss_point a sign' word hw z hzi _ hV0
      (fun l v hv => hL.2.1 sign' i 0 l (hreqW sign' l) v (hwordW word hw v hv)
        (symbolRootBackground_prepared C i hi hW (A.test a) sign' l below)
        ((E a).background_zero_prefix l sign' i hzi))
      (fun l hl => by
        have h := hScales sign' i l hl hzi
        have := abs_nonneg (((A.test a).geometry.determination sign' i).scale l z).re
        linarith)
  · intro eta c0 hEta hc0 a j z hJ sign l α hjl hα word hw hzl hzL
    have hV0 : 0 ≤ eta * (A.test a).path.joinCost j z.re + c0 := by
      have h := hJ.2.2.2 sign l l hjl le_rfl hzl
      have := logPlusNorm_nonneg (((A.test a).geometry.determination sign l).scale l z)
      have := abs_nonneg (((A.test a).geometry.determination sign l).scale l z).re
      linarith
    refine hsplit a sign l α word z _ (by positivity) (fun hli hα0 => ?_)
    subst hli
    subst hα0
    exact hloss_point a sign word hw z hzl _ hV0
      (fun l' v hv => by
        rw [(E a).background_zero_value l' sign l v z hzl]
        exact hJ.2.2.1 sign l l' hjl v (hwordW word hw v hv) hzl)
      (fun l' hl' => by
        have h := hJ.2.2.2 sign l l' hjl hl' hzl
        have := abs_nonneg (((A.test a).geometry.determination sign l).scale l' z).re
        linarith)
  · exact ⟨reserve, hcommon, hreserve, horigins⟩

open Hilbert16.ExponentialMonomial in
/-- Forgetting retained origins gives the original label-bound existence statement. -/
theorem symbolLabelBounds_exists (hdep : i ∉ Set.range F.freeNode) :
    ∀ (BA : BandAtlas (symbolBandData C D i hi slot σ hsource)) (R : PacketRequest m n k b)
      (hR : PrefixTailRequest i 0 R), TailUsesGuarded R →
      ∀ (W : PacketRequest m n k b) (hW : (symbolDemand C i hi R).Refines W)
      (ι : Type) (A : ControlledPacketTests F b W ι)
      (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
      PacketLabelGrowth A E (symbolDemand C i hi R) K →
        Nonempty (TailLabelBoundsOn (bandPart i 0 R) BA.atlas A E B
          (fun a => symbolEval C D i hi slot σ hsource BA R hR W hW (A.test a) (E a))) := by
  intro BA R hR hG W hW ι A E B K hK
  obtain ⟨paired⟩ := symbolLabelBounds_with_retainedOrigins_exists C D i hi slot σ hsource hdep
    BA R hR hG W hW ι A E B K hK
  exact ⟨paired.val⟩

/-- Transport of a representative at a point along an equality of lifted functions. -/
def repAtOfEq {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g) {t : Tag}
    {x : ComplexSpace d} (r : RepresentativeAt g t x) : RepresentativeAt f t x := h ▸ r

theorem repAtOfEq_spec {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g) {t : Tag}
    {x : ComplexSpace d} (r : RepresentativeAt g t x) :
    f.value (repAtOfEq h r).representative = g.value r.representative ∧
      f.domain (repAtOfEq h r).representative = g.domain r.representative ∧
      f.tag (repAtOfEq h r).representative = t := by
  subst h
  exact ⟨rfl, rfl, r.same_lift⟩

theorem inChild_child (i : Fin m) (hi : i.val + 1 < m) (a : ℝ) :
    InChild i (0 : Space i.val) a (PacketLabel.child i 0 a) := by
  refine ⟨by simp [PacketLabel.child], fun l => ?_, ?_⟩
  · simp [PacketLabel.child, Fin.snoc, l.isLt]
  · simp [PacketLabel.child, Fin.snoc]

/-- The smallest gap between a requested band-`i` budget and the first exponent of
the series above it (at most one). -/
def seriesGap {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
    (s : TailSeries C D i hi) (R : PacketRequest m n k b) : ℝ :=
  ((bandTransitions i R).map fun t => s.cutoffAbove t.budget - t.budget).foldr min 1

theorem seriesGap_pos {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} (s : TailSeries C D i hi) (R : PacketRequest m n k b) :
    0 < seriesGap s R := by
  refine foldr_min_one_pos _ fun x hx => ?_
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
  linarith [s.lt_cutoffAbove t.budget]

theorem seriesGap_le {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} (s : TailSeries C D i hi) (R : PacketRequest m n k b)
    {t : TransitionRequest m} (ht : t ∈ bandTransitions i R) :
    seriesGap s R ≤ s.cutoffAbove t.budget - t.budget :=
  foldr_min_one_le _ _ (List.mem_map.mpr ⟨t, ht, rfl⟩)

open Hilbert16.ExponentialMonomial in
/-- The band-`i` transitions of the owning symbol: the remainder of the symbol
after the partial sum of its band series below the cutoff is exponentially small
in `Z_{i,i}` at the budget, with every demanded derivative, once the side weight
pays the coefficient growth. The cutoff of a budget `M` is the first exponent of
the series above `M`, and the band approximation is taken with half the smallest
gap as its loss. Source: 04-calculus.tex:101–109,141–158,315–390. The finite order and retained gaps stay fixed on a longer
backward interval, 03-separation.tex:1380–1392 and 04-calculus.tex:46–77,288–313. -/
theorem symbolTransitions_exists_items (hdep : i ∉ Set.range F.freeNode) :
    ∃ sideNeed : PacketRequest m n k b → ℝ → ℝ,
      (∀ (R : PacketRequest m n k b) (W K : ℝ), sideNeed (R.raiseSideWeight W) K = sideNeed R K) ∧
      (∀ (R : PacketRequest m n k b) c (hc : R.backstep ≤ c) K,
        sideNeed (R.withBackstep c hc) K = sideNeed R K) ∧
      (NeedBeforeCeiling sideNeed ∧
      ∀ (BA : BandAtlas (symbolBandData C D i hi slot σ hsource)) (R : PacketRequest m n k b)
        (hR : PrefixTailRequest i 0 R), TailUsesGuarded R →
        ∀ (W : PacketRequest m n k b) (hW : (symbolDemand C i hi R).Refines W)
        (ι : Type) (A : ControlledPacketTests F b W ι)
        (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
        PacketLabelGrowth A E (symbolDemand C i hi R) K → sideNeed R K ≤ R.minimumSideWeight →
          ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
            ∃ K' : ℝ, Nonempty (∀ t ∈ (bandPart i 0 R).transitions,
              TailTransitionOn (bandPart i 0 R) BA.atlas A E
                (fun a => symbolEval C D i hi slot σ hsource BA R hR W hW (A.test a) (E a)) t H K')) := by
  classical
  have hA := symbolApprox_exists_items C D i hi slot σ hsource hdep
  have hε : ∀ R : PacketRequest m n k b, 0 < seriesGap (symbolSeries C D i hi slot σ hsource) R / 2 :=
    fun R => half_pos (seriesGap_pos _ R)
  refine ⟨fun R K => (hA _ (hε R)).choose R K, fun R W K => (hA _ (hε R)).choose_spec.1 R W K,
    fun R c hc K => (hA _ (hε R)).choose_spec.2.1 R c hc K, ?_, ?_⟩
  · intro R R' h K
    have hg : seriesGap (symbolSeries C D i hi slot σ hsource) R' / 2 =
        seriesGap (symbolSeries C D i hi slot σ hsource) R / 2 := by
      unfold seriesGap bandTransitions
      rw [h.transitions]
    have key : ∀ (e₁ e₂ : ℝ) (h₁ : 0 < e₁) (h₂ : 0 < e₂), e₁ = e₂ → (hA e₁ h₁).choose = (hA e₂ h₂).choose := by
      intro e₁ e₂ h₁ h₂ he
      subst he
      rfl
    show (hA _ (hε R)).choose R K = (hA _ (hε R')).choose R' K
    rw [key _ _ (hε R') (hε R) hg]
    exact (hA _ (hε R)).choose_spec.2.2.1 R R' h K
  intro BA R hR hG W hW ι A E B K hK hside
  set s := symbolSeries C D i hi slot σ hsource with hs
  obtain ⟨-, -, -, happ⟩ := (hA _ (hε R)).choose_spec
  have ap := fun t (ht : t ∈ bandTransitions i R) => happ R hR hG W hW ι A E B K hK hside t ht
  have KH := fun t (ht : t ∈ bandTransitions i R) =>
    (ap t ht).approx (s.cutoffAbove t.budget) (s.cutoffAbove_le t.budget)
  let H : RateThreshold m := ⟨B.threshold.comparisons ++ (displayedGrowthThreshold A).comparisons ++
    (bandTransitions i R).attach.flatMap fun t => (KH t.1 t.2).choose_spec.choose.comparisons⟩
  let K' : ℝ := ((bandTransitions i R).attach.map fun t => |(KH t.1 t.2).choose|).foldr max 0
  refine ⟨H, ?_, K', ⟨fun t ht => ?_⟩⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact B.threshold_expressions e he
      · exact displayedGrowthThreshold_expressions A e he
    · obtain ⟨t, _, he⟩ := List.mem_flatMap.mp he
      exact (KH t.1 t.2).choose_spec.choose_spec.1 e he
  have ht' : t ∈ bandTransitions i R := ht
  have hH : ∀ a u, H.Ready (A.test a).path u →
      (KH t ht').choose_spec.choose.Ready (A.test a).path u := fun a u hr e he =>
    hr e (List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨t, ht'⟩, List.mem_attach _ _, he⟩))
  have hHd : ∀ a u, H.Ready (A.test a).path u → (displayedGrowthThreshold A).Ready (A.test a).path u :=
    fun a u hr e he => hr e (List.mem_append_left _ (List.mem_append_right _ he))
  have hHB : ∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons :=
    fun e he => List.mem_append_left _ (List.mem_append_left _ he)
  have back : R.backstep ≤ W.backstep := hW.2.2.2.2.2.2.2.2.2.2.1
  have hKt : |(KH t ht').choose| ≤ K' :=
    le_foldr_max_zero _ _ (List.mem_map.mpr ⟨⟨t, ht'⟩, List.mem_attach _ _, rfl⟩)
  have hgap := seriesGap_le s R ht'
  have hbound := (KH t ht').choose_spec.choose_spec.2
  have hreps := (ap t ht').reps
  have hcle := s.cutoffAbove_le t.budget
  have hband : t.band = i := of_decide_eq_true (List.mem_filter.mp ht').2
  have hpre := (hR.2 t (List.mem_filter.mp ht').1).2
  rcases t with ⟨sign, band, pv, M⟩
  dsimp only at hband hpre hgap hbound hreps hcle hKt hH ⊢
  subst hband
  have hpv : pv = 0 := funext fun l => hpre l l.isLt
  subst hpv
  set c := s.cutoffAbove M with hc
  -- representatives at the input points of fringe points
  have hdom : ∀ a z, z ∈ bandFringe A E a sign band →
      z ∈ ((A.test a).geometry.room sign band).domain := fun a z hz => hz.1.1
  have pnon : ∀ a z, z ∈ bandFringe A E a sign band →
      Nonempty (RepresentativeAt (owningDerivativeFunction C sign band slot) ((E a).lift sign band)
        ((A.test a).input z)) := by
    intro a z hz
    obtain ⟨_, r, _, hzW, htag, hd⟩ := owningDerivative_local_coverage (E a) sign band slot z (hdom a z hz)
    exact ⟨⟨r, hd z ⟨hzW, hdom a z hz⟩, htag⟩⟩
  have lnon : ∀ a z, z ∈ bandFringe A E a sign band →
      Nonempty (RepresentativeAt (C.logarithm sign band band) ((E a).lift sign band)
        ((A.test a).input z)) := by
    intro a z hz
    obtain ⟨_, r, _, hzW, htag, hd⟩ :=
      ((E a).logarithm sign band band).locally_represented z (hdom a z hz)
    exact ⟨⟨r, (hd z ⟨hzW, hdom a z hz⟩).1, htag.trans ((E a).logarithm_lift sign band band)⟩⟩
  have cnon : ∀ a z, z ∈ bandFringe A E a sign band → ∀ c' ∈ s.terms c,
      Nonempty (RepresentativeAt ((s.coef c').fn sign) ((E a).lift sign ⟨band.val + 1, hi⟩)
        ((A.test a).input z)) := fun a z hz c' hc' =>
    hreps c' ((s.mem_terms _ _).mp hc').1 (lt_of_lt_of_le ((s.mem_terms _ _).mp hc').2 hcle) a sign z hz
  have hroot : BA.atlas.raw sign ⟨band.castSucc, 0⟩ = owningDerivativeFunction C sign band slot :=
    BA.root_eq sign
  have hchild : ∀ c' : ℝ, BA.atlas.raw sign (PacketLabel.child band 0 c') = (s.coef c').fn sign :=
    fun c' => (BA.child_raw sign c' _ (inChild_child band hi c')).trans
      (((s.coef c').tail).root_eq sign)
  let parent := fun a z (hz : z ∈ bandFringe A E a sign band) =>
    (repAtOfEq hroot (pnon a z hz).some)
  let rate := fun a z (hz : z ∈ bandFringe A E a sign band) => (lnon a z hz).some
  let child := fun a z (hz : z ∈ bandFringe A E a sign band) (c' : s.terms c) =>
    (repAtOfEq (hchild c'.1) (cnon a z hz c'.1 c'.2).some)
  let remFun := fun a z (hz : z ∈ bandFringe A E a sign band) =>
    fun x => (BA.atlas.raw sign ⟨band.castSucc, 0⟩).value (parent a z hz).representative x -
      ∑ a' : s.terms c, Complex.exp (-(a'.val : ℂ) *
        Complex.exp ((C.logarithm sign band band).value (rate a z hz).representative x)) *
          (BA.atlas.raw sign (PacketLabel.child band 0 a'.val)).value
            (child a z hz a').representative x
  have orig (a : ι) := (A.test a).ownerRegion_onTail_subset
    (symbolEval C D band hi slot σ hsource BA R hR W hW (A.test a) (E a)).room
  let tr : PrefixTruncation BA.atlas.tree sign band 0 M :=
    ⟨c, s.lt_cutoffAbove M, s.terms c, fun a' => by rw [s.mem_terms, BA.root_children]; rfl⟩
  refine {
    truncation := tr
    truncation_terms := fun a' ha' => by
      have := ((s.mem_terms _ _).mp ha').2
      have := le_max_right 0 M
      linarith
    remainder := fun a word z => if hz : z ∈ bandFringe A E a sign band then
      complexIndependentJet word (remFun a z hz) ((A.test a).input z) else 0
    local_remainder := ?_
    estimate := ?_ }
  · intro a z point
    have hz : z ∈ bandFringe A E a sign band :=
      mem_bandFringe B (orig a sign band .fringe point.1)
        ⟨(sub_le_sub_left back _).trans point.2.1,
        fun e he => point.2.2 e (hHB e he)⟩
    have hp := repAtOfEq_spec hroot (pnon a z hz).some
    have hr := (rate a z hz)
    refine ⟨((BA.atlas.raw sign ⟨band.castSucc, 0⟩).domain (parent a z hz).representative ∩
        ((C.logarithm sign band band).domain (rate a z hz).representative ∩
          ⋂ a' ∈ (Finset.univ : Finset (s.terms c)),
            (BA.atlas.raw sign (PacketLabel.child band 0 a'.val)).domain
              (child a z hz a').representative)),
      (parent a z hz).representative, fun a' => (child a z hz a').representative,
      (rate a z hz).representative, ?_, ?_, Set.inter_subset_left, ?_, fun a' => ⟨?_, ?_⟩,
      ?_, ?_, fun word => by simp only [hz, dite_true]; rfl⟩
    · refine ((BA.atlas.raw sign _).domain_open _).inter
        (((C.logarithm sign band band).domain_open _).inter (isOpen_biInter_finset fun a' _ =>
          (BA.atlas.raw sign _).domain_open _))
    · refine ⟨(parent a z hz).contains, (rate a z hz).contains, Set.mem_iInter₂.mpr fun a' _ =>
        (child a z hz a').contains⟩
    · exact (parent a z hz).same_lift
    · intro y hy
      exact Set.mem_iInter₂.mp hy.2.2 a' (Finset.mem_univ _)
    · rw [(child a z hz a').same_lift]
      exact ((symbolEval C D band hi slot σ hsource BA R hR W hW (A.test a) (E a)).lift sign
        ⟨band.val + 1, hi⟩ (childPrefix band a'.val)).symm
    · intro y hy
      exact hy.2.1
    · exact (rate a z hz).same_lift
  · intro a word hw z point
    have hz : z ∈ bandFringe A E a sign band :=
      mem_bandFringe B (orig a sign band .fringe point.1)
        ⟨(sub_le_sub_left back _).trans point.2.1,
        fun e he => point.2.2 e (hHB e he)⟩
    have hr : H.Ready (A.test a).path z.re := point.2.2
    simp only [hz, dite_true]
    have hY := (displayedGrowth_point A a (BandRoom.fringe_subset_belowSide _ hz.1) (hHd a _ hr)).1
    have hlen : word.length ≤ wordBound R := Finset.le_sup (f := List.length) hw
    have hfun : remFun a z hz = fun y => symbolGerm C band slot A E a sign z y -
        ∑ c' ∈ (s.terms c).attach, bandWeight (rate a z hz) c'.1 y *
          ((s.coef c'.1).fn sign).value (cnon a z hz c'.1 c'.2).some.representative y := by
      funext y
      have h1 : symbolGerm C band slot A E a sign z =
          (owningDerivativeFunction C sign band slot).value (pnon a z hz).some.representative := by
        simp only [symbolGerm, repValue, dif_pos (pnon a z hz)]
      simp only [remFun, parent, child, rate]
      rw [h1, (repAtOfEq_spec hroot (pnon a z hz).some).1, ← Finset.univ_eq_attach]
      congr 1
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [(repAtOfEq_spec (hchild a'.1) (cnon a z hz a'.1 a'.2).some).1]
      rfl
    rw [hfun]
    have hb := hbound a sign z hz (hH a _ hr) (rate a z hz)
      (fun c' hc' => (cnon a z hz c' hc').some) word hlen
    refine hb.trans ?_
    set Y := (((A.test a).geometry.determination sign band).scale band z).re
    have hexp : Real.exp (-(c - seriesGap s R / 2) * Y) ≤ Real.exp (-M * Y) := by
      apply Real.exp_le_exp.mpr
      have : M ≤ c - seriesGap s R / 2 := by linarith [seriesGap_pos s R]
      nlinarith
    calc (KH ⟨sign, band, 0, M⟩ ht').choose * Real.exp (-(c - seriesGap s R / 2) * Y)
        ≤ |(KH ⟨sign, band, 0, M⟩ ht').choose| * Real.exp (-(c - seriesGap s R / 2) * Y) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
      _ ≤ K' * Real.exp (-M * Y) :=
          mul_le_mul hKt hexp (Real.exp_pos _).le ((abs_nonneg _).trans hKt)

open Hilbert16.ExponentialMonomial in
/-- The band-`i` transitions of the owning symbol; old form. Source: 04-calculus.tex:101–109,141–158,315–390. -/
theorem symbolTransitions_exists (hdep : i ∉ Set.range F.freeNode) :
    ∃ sideNeed : PacketRequest m n k b → ℝ → ℝ,
      (∀ (R : PacketRequest m n k b) (W K : ℝ), sideNeed (R.raiseSideWeight W) K = sideNeed R K) ∧
      (∀ (R : PacketRequest m n k b) c (hc : R.backstep ≤ c) K,
        sideNeed (R.withBackstep c hc) K = sideNeed R K) ∧
      ∀ (BA : BandAtlas (symbolBandData C D i hi slot σ hsource)) (R : PacketRequest m n k b)
        (hR : PrefixTailRequest i 0 R), TailUsesGuarded R →
        ∀ (W : PacketRequest m n k b) (hW : (symbolDemand C i hi R).Refines W)
        (ι : Type) (A : ControlledPacketTests F b W ι)
        (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
        PacketLabelGrowth A E (symbolDemand C i hi R) K → sideNeed R K ≤ R.minimumSideWeight →
          ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
            ∃ K' : ℝ, Nonempty (∀ t ∈ (bandPart i 0 R).transitions,
              TailTransitionOn (bandPart i 0 R) BA.atlas A E
                (fun a => symbolEval C D i hi slot σ hsource BA R hR W hW (A.test a) (E a)) t H K') := by
  obtain ⟨sideNeed, a, b', -, c⟩ := symbolTransitions_exists_items C D i hi slot σ hsource hdep
  exact ⟨sideNeed, a, b', c⟩

/-- The band estimates of every grafted atlas of the owning symbol.
Source: 04-calculus.tex:101–158,315–390. -/
theorem symbolBandEstimates (hdep : i ∉ Set.range F.freeNode)
    (BA : BandAtlas (symbolBandData C D i hi slot σ hsource)) : Nonempty (BandRootEstimates BA) := by
  obtain ⟨growth, hgr, hgs, hgrowth⟩ := symbolGrowth_exists C D i hi slot σ hsource hdep
  obtain ⟨sideNeed, hsn, _, htr⟩ := symbolTransitions_exists C D i hi slot σ hsource hdep
  have spec := symbolDemand_spec C i hi
  refine ⟨{
    demand := fun R _ => symbolDemand C i hi R
    demand_root := fun R _ sign => spec.root R sign
    demand_guarded := fun R _ h => spec.guarded R h
    demand_band := fun R _ => spec.band R
    demand_only := fun R _ => spec.only R
    demand_loose := fun R _ => spec.loose R
    demand_orders := fun R _ => ⟨rfl, rfl⟩
    demand_raiseSideWeight := fun R _ W => spec.raiseSideWeight R W
    demand_transitions := fun L R _ _ => symbolDemand_transitions C i hi L R
    demand_growthExtension := fun L R _ _ h => spec.growthExtension L R h
    demand_mono := fun _ _ _ _ h => symbolDemand_mono C i hi h
    demand_itemFits := (symbolDemand_itemFits C i hi).elim fun X hX => ⟨X, fun L R _ _ h => hX L R h⟩
    demand_floor := (symbolDemand_open_floor C C.labelDomains_open C.useDomains_open i hi).elim fun Lst h => ⟨Lst, h.1, h.2.1, fun E _ hE => h.2.2 E hE⟩
    evaluate := fun R hR W hW T E => symbolEval C D i hi slot σ hsource BA R hR W hW T E
    evaluate_weaken := fun R hR W W' hW hW' h hB T E =>
      symbolEvaluation_weaken C D i hi slot σ hsource BA R hR W W' hW hW' h hB T E
    demand_sameShape := fun _ _ _ _ h => symbolDemand_sameShape C i hi h
    growth_sameShape := hgs
    growth := growth
    growth_raiseSideWeight := hgr
    growthOfBase := hgrowth BA
    sideNeed := sideNeed
    sideNeed_raiseSideWeight := hsn
    bounds := ?_ }⟩
  intro R hR hG W hW ι A E B K hK hside
  obtain ⟨LB⟩ := symbolLabelBounds_exists C D i hi slot σ hsource hdep BA R hR hG W hW ι A E B K hK
  obtain ⟨H, hH, K', ⟨hT⟩⟩ := htr BA R hR hG W hW ι A E B K hK hside
  exact ⟨{
    toTailLabelBoundsOn := LB
    transitionThreshold := H
    transitionThreshold_expressions := hH
    transitionConstant := K'
    transition := hT }⟩

end

end Hilbert16.OwningSymbols
