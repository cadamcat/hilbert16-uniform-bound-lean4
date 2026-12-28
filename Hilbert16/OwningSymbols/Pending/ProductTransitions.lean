import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.BackstepRequests
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.OwningSymbols.LeafRoom
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.PairedProductDemand
import Hilbert16.OwningSymbols.Pending.FactorRequests
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.VerticalPhase
import Hilbert16.PacketCalculus.AmbientJetBounds
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.PacketCalculus.Pending.OrdinaryCoefficientJetBound
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductCoefficients
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-!
# Transitions of product tails

Source: 04-calculus.tex:280–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Hilbert16.ExponentialMonomial Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The transition estimates of one input to a product, read on the
selected common flag. Source: 04-calculus.tex:95 to 04-calculus.tex:127 and 04-calculus.tex:280 to 04-calculus.tex:313. -/
structure ProductFactorTransitionsOn (S : PacketRequest m n k b) (V : PacketAtlas Tag F n b)
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (L : ∀ i, TailEvalOn S V (E i)) where
  /-- The readiness for the retained transitions. Source: `04-calculus.tex:101–127`. -/
  transitionThreshold : RateThreshold m
  /-- The readiness uses comparisons of the actual test family.
  Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,101–127`. -/
  transitionThreshold_expressions : ∀ e ∈ transitionThreshold.comparisons,
    ∃ t ∈ A.threshold.comparisons, e.1 = t.1
  /-- The common remainder constant of the factor on the family.
  Source: `04-calculus.tex:101–127,280–313`. -/
  transitionConstant : ℝ
  /-- The finite transition receipts read at their requested owning fringes.
  Source: `04-calculus.tex:101–127,280–313`. -/
  transition : ∀ t ∈ S.transitions,
    TailTransitionOn S V A E L t transitionThreshold transitionConstant
  /-- Main labels and incoming uses are covered at one threshold of the same family.
  Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,280–313. -/
  coverage : ∃ G : RateThreshold m,
    (∀ e ∈ G.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
    ∀ i sign α (z : ℂ), ((A.test i).onTail S (L i).room).InWindow G z.re →
      (A.test i).MainDemandAt S sign α z → z ∈ (L i).domain sign α

private def FactorReadsAt {S W : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {T : PacketTest F n b W} {E : PacketEvaluation C T}
    (L : TailEvalOn S V E) (z : ℂ) : Prop :=
  ∀ sign α, T.MainDemandAt S sign α z → z ∈ L.domain sign α

section

variable {C leftCore rightCore : PacketCore Tag F n b}
  {leftData : PacketData leftCore} {rightData : PacketData rightCore}
  {p : Fin m} {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
  (T₁ : PacketTailCore leftCore leftData p π g) (T₂ : PacketTailCore rightCore rightData p π' h)
  (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)

private theorem product_norm_le_exp_logPlusNorm (z : ℂ) :
    ‖z‖ ≤ Real.exp (logPlusNorm z) := by
  have hpos : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  calc
    ‖z‖ ≤ max 1 ‖z‖ := le_max_right _ _
    _ = Real.exp (Real.log (max 1 ‖z‖)) := (Real.exp_log hpos).symm
    _ = Real.exp (logPlusNorm z) := rfl

private theorem product_castLeaf_label_leaf (ν : Space m)
    (h : (PacketLabel.leaf m ν).1.val = m) : castLeaf (PacketLabel.leaf m ν) h = ν := by
  have hlast : (PacketLabel.leaf m ν).1.val = m := by simp [PacketLabel.leaf]
  calc
    castLeaf (PacketLabel.leaf m ν) h = castLeaf (PacketLabel.leaf m ν) hlast := by
      congr 1
    _ = ν := by
      funext j
      change ν (Fin.cast hlast j) = ν j
      have hj : Fin.cast hlast j = j := by
        apply Fin.ext
        rfl
      rw [hj]

private theorem product_later_child_norm_bound
    {Labels S W : PacketRequest m n k b} {ι : Type}
    {V : PacketAtlas Tag F n b} {A : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {B : DifferentiatedPacketBounds A E}
    {L : ∀ i, TailEvalOn S V (E i)} {K K₀ η : ℝ}
    (hGrowth : TailLabelGrowth Labels S V A L K)
    (hK : K ≤ K₀) (hK₀ : 0 ≤ K₀)
    (hside : 2 * (K₀ + 1) / η ≤ W.minimumSideWeight)
    (hη : 0 < η) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign (j : Fin m) (hj : j.val + 1 < m) (α : Space j.val) (a : ℝ)
        (huse : (⟨sign, PacketLabel.child j α a, none, j, .fringe⟩ : PacketDomainUse m) ∈
          Labels.domainUses)
        (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ Labels.derivatives)
        z, z ∈ ((A.test i).geometry.room sign j).fringe →
          B.threshold.Ready (A.test i).path z.re →
          ((A.test i).workingAnchor - S.backstep < z.re ∧ H.Ready (A.test i).path z.re) →
          ‖((L i).raw sign (PacketLabel.child j α a)).jet word z‖ ≤
            Real.exp (η * (((A.test i).geometry.determination sign j).scale j z).re + K₀) := by
  rcases hGrowth with ⟨HG, hHG, hbelow, _⟩
  obtain ⟨HM, hHM, hmargin⟩ :=
    Hilbert16.PacketCalculus.SourceAlgebra.next_phase_growth_at_margin
      B.toUniformPacketBounds K₀ hK₀ η hη hside
  refine ⟨⟨HG.comparisons ++ HM.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHG e he
    · exact hHM e he
  · intro i sign j hj α a huse word hword z hz hB hH
    let l : Fin m := ⟨j.val + 1, hj⟩
    have hbelowSide :=
      (Hilbert16.PacketCalculus.SourceAlgebra.fringe_subset_next_belowSide
        (A.test i).geometry hj hz).1
    have hScale : 0 ≤
        (((A.test i).geometry.determination sign l).scale l z).re :=
      ((A.test i).geometry.scale_re_positive le_rfl hbelowSide.1).le
    have hExceptional : 0 ≤ (A.test i).path.enteringExceptional l :=
      (A.test i).path.enteringExceptional_nonnegative l
    have hHgrowth : HG.Ready (A.test i).path z.re := by
      intro e he
      exact hH.2 e (List.mem_append_left _ he)
    have hHmargin : HM.Ready (A.test i).path z.re := by
      intro e he
      exact hH.2 e (List.mem_append_right _ he)
    have htail := (A.test i).mem_ownerRegion_onTail (L i).room sign l .band hH.1 hbelowSide
    have hfringe := (A.test i).mem_ownerRegion_onTail (L i).room sign j .fringe hH.1 hz
    have hpoint := hbelow i sign l (Fin.snoc α a) word hword z
      ⟨⟨htail, hH.1.le, hHgrowth⟩,
        Or.inr ⟨_, huse, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hfringe⟩⟩
    have hpointGrowth : logPlusNorm (((L i).raw sign
        (⟨l.castSucc, Fin.snoc α a⟩ : PacketLabel m)).jet word z) ≤
        K₀ * (((A.test i).geometry.determination sign l).scale l z).re +
          K₀ * (A.test i).path.enteringExceptional l := by
      have h1 := mul_nonneg (sub_nonneg.mpr hK) hScale
      have h2 := mul_nonneg (sub_nonneg.mpr hK) hExceptional
      linarith
    have hpoint' : logPlusNorm (((L i).raw sign (PacketLabel.child j α a)).jet word z) ≤
        K₀ * (((A.test i).geometry.determination sign l).scale l z).re +
          K₀ * (A.test i).path.enteringExceptional l := by
      have hscaleEq : (⟨l.castSucc, Fin.snoc α a⟩ : PacketLabel m) =
          PacketLabel.child j α a := by simp [PacketLabel.child, l]
      rw [hscaleEq] at hpointGrowth
      exact hpointGrowth
    have hmargin' := hmargin i sign j hj z hz hB hHmargin
      (((L i).raw sign (PacketLabel.child j α a)).jet word z) hpoint'
    exact (product_norm_le_exp_logPlusNorm _).trans
      (Real.exp_le_exp.mpr hmargin')

private theorem product_terminal_single_bound
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {V : PacketAtlas Tag F n b} {S : PacketRequest m n k b}
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p (π + π') R)
    (hV : V ∈ [T₁.atlas, T₂.atlas])
    (L : ∀ i, TailEvalOn S V (E i))
    {indices : Finset (Bool × PacketLabel m)}
    (hS : ∀ sign α, (sign, α) ∈ indices →
      (sign, α) ∈ pairedProductCutLabels T₁ T₂ R)
    (hW : (pairedProductLeafDemand T₁ T₂ hN₁ hN₂ R hR).Refines W)
    (sign : Bool) (ν : Space m) (hlabel : (sign, PacketLabel.leaf m ν) ∈ indices)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ W.derivatives) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i z, z ∈ (L i).domain sign (PacketLabel.leaf m ν) →
      (∃ j, z ∈ ((A.test i).geometry.room sign j).domain) →
      logPlusNorm (((L i).raw sign (PacketLabel.leaf m ν)).jet word z) ≤ M := by
  classical
  let Q := pairedProductDemand T₁ T₂ hN₁ hN₂ R hR
  let Cut := pairedProductLeafDemand T₁ T₂ hN₁ hN₂ R hR
  let ρ := (leafRoomRequestSelected_terminal hV (pairedProductCutLabels T₁ T₂ R) Q sign ν (hS sign _ hlabel)).choose
  have hρpos := (leafRoomRequestSelected_terminal hV (pairedProductCutLabels T₁ T₂ R) Q sign ν (hS sign _ hlabel)).choose_spec.1
  have hKdomain : Metric.closedBall (germPoint b) (2 * ρ) ⊆ (V.coefficient sign ν).domain := by
    intro y hy
    have hy3 : y ∈ Metric.closedBall (germPoint b) (3 * ρ) := by
      rw [Metric.mem_closedBall] at hy ⊢
      nlinarith
    exact (leafRoomRequestSelected_terminal hV (pairedProductCutLabels T₁ T₂ R) Q sign ν (hS sign _ hlabel)).choose_spec.2.2 hy3
  obtain ⟨M₀, hM₀⟩ := ordinaryCoefficient_jet_bounded (V.coefficient sign ν)
    (isCompact_closedBall (germPoint b) (2 * ρ))
    hKdomain
    word
  refine ⟨Real.log (max 1 M₀), Real.log_nonneg (le_max_left _ _), ?_⟩
  intro i' z' hz' hroom'
  obtain ⟨jroom, hzroom⟩ := hroom'
  have hlarger : (A.test i').ordinary.value z' ∈ Cut.ordinary.larger := by
    rcases hW with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hord, _⟩
    exact hord ((A.test i').room_ordinary_range hzroom).2
  have hball := (leafRoomRequestSelected_terminal hV (pairedProductCutLabels T₁ T₂ R) Q sign ν (hS sign _ hlabel)).choose_spec.2.1 hlarger
  have hxord : ordinaryProjection ((A.test i').input z') ∈ Metric.closedBall (germPoint b) (2 * ρ) := by
    rw [ordinaryProjection_test_input]
    exact Metric.ball_subset_closedBall hball
  have hcoeff : ordinaryProjection ((A.test i').input z') ∈ (V.coefficient sign ν).domain :=
    hKdomain hxord
  obtain ⟨U, r, hUopen, hzU, _, hlocal⟩ :=
    (L i').raw sign (PacketLabel.leaf m ν) |>.locally_represented z' hz'
  let U' := (V.raw sign (PacketLabel.leaf m ν)).domain r ∩
    ordinaryProjection ⁻¹' (V.coefficient sign ν).domain
  have hU'open : IsOpen U' :=
    (V.raw sign (PacketLabel.leaf m ν)).domain_open r |>.inter
      ((V.coefficient sign ν).domain_open.preimage (ordinaryProjectionCLM n k).continuous)
  have hzU' : (A.test i').input z' ∈ U' := by
    exact ⟨(hlocal z' ⟨hzU, hz'⟩).1, hcoeff⟩
  have hevent : (V.raw sign (PacketLabel.leaf m ν)).value r =ᶠ[𝓝 ((A.test i').input z')]
      fun y => (V.coefficient sign ν).value (ordinaryProjection y) := by
    apply Filter.eventually_of_mem (hU'open.mem_nhds hzU')
    intro y hy
    exact V.terminal_identity sign ν r y hy.1 hy.2
  have hjetEq := (complexIndependentJet_eventuallyEq hevent word).self_of_nhds
  have hjet := (hlocal z' ⟨hzU, hz'⟩).2 word
  have hnorm := hM₀ ((A.test i').input z') hxord
  rw [hjet, hjetEq]
  unfold logPlusNorm
  apply Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  exact max_le_max le_rfl hnorm

private noncomputable def product_terminal_boundAt
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {V : PacketAtlas Tag F n b} {S : PacketRequest m n k b}
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p (π + π') R)
    (hV : V ∈ [T₁.atlas, T₂.atlas])
    (L : ∀ i, TailEvalOn S V (E i))
    {indices : Finset (Bool × PacketLabel m)}
    (hS : ∀ sign α, (sign, α) ∈ indices →
      (sign, α) ∈ pairedProductCutLabels T₁ T₂ R)
    (hW : (pairedProductLeafDemand T₁ T₂ hN₁ hN₂ R hR).Refines W)
    (x : (Bool × PacketLabel m) × List (ComplexDerivativeSlot (n + k)))
    (hx : x.1 ∈ indices ∧ x.1.2.1.val = m ∧ x.2 ∈ W.derivatives) : ℝ := by
  let ν := castLeaf x.1.2 hx.2.1
  have hleaf : x.1.2 = PacketLabel.leaf m ν :=
    Hilbert16.PacketCalculus.packetLabel_eq_leaf' x.1.2 hx.2.1
  have hlabel : (x.1.1, PacketLabel.leaf m ν) ∈ indices := hleaf ▸ hx.1
  exact (product_terminal_single_bound (R := R) (hR := hR) T₁ T₂ hN₁ hN₂ hV L hS hW
    x.1.1 ν hlabel x.2 hx.2.2).choose

private theorem product_terminal_boundAt_nonneg
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {V : PacketAtlas Tag F n b} {S : PacketRequest m n k b}
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p (π + π') R)
    (hV : V ∈ [T₁.atlas, T₂.atlas])
    (L : ∀ i, TailEvalOn S V (E i))
    {indices : Finset (Bool × PacketLabel m)}
    (hS : ∀ sign α, (sign, α) ∈ indices →
      (sign, α) ∈ pairedProductCutLabels T₁ T₂ R)
    (hW : (pairedProductLeafDemand T₁ T₂ hN₁ hN₂ R hR).Refines W)
    (x : (Bool × PacketLabel m) × List (ComplexDerivativeSlot (n + k)))
    (hx : x.1 ∈ indices ∧ x.1.2.1.val = m ∧ x.2 ∈ W.derivatives) :
    0 ≤ product_terminal_boundAt (R := R) (hR := hR) T₁ T₂ hN₁ hN₂ hV L hS hW x hx := by
  let ν := castLeaf x.1.2 hx.2.1
  have hleaf : x.1.2 = PacketLabel.leaf m ν :=
    Hilbert16.PacketCalculus.packetLabel_eq_leaf' x.1.2 hx.2.1
  have hlabel : (x.1.1, PacketLabel.leaf m ν) ∈ indices := hleaf ▸ hx.1
  change 0 ≤ (product_terminal_single_bound (R := R) (hR := hR) T₁ T₂ hN₁ hN₂ hV L hS hW
    x.1.1 ν hlabel x.2 hx.2.2).choose
  exact (product_terminal_single_bound (R := R) (hR := hR) T₁ T₂ hN₁ hN₂ hV L hS hW
    x.1.1 ν hlabel x.2 hx.2.2).choose_spec.1

private theorem product_terminal_boundAt_spec
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {V : PacketAtlas Tag F n b} {S : PacketRequest m n k b}
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p (π + π') R)
    (hV : V ∈ [T₁.atlas, T₂.atlas])
    (L : ∀ i, TailEvalOn S V (E i))
    {indices : Finset (Bool × PacketLabel m)}
    (hS : ∀ sign α, (sign, α) ∈ indices →
      (sign, α) ∈ pairedProductCutLabels T₁ T₂ R)
    (hW : (pairedProductLeafDemand T₁ T₂ hN₁ hN₂ R hR).Refines W)
    (x : (Bool × PacketLabel m) × List (ComplexDerivativeSlot (n + k)))
    (hx : x.1 ∈ indices ∧ x.1.2.1.val = m ∧ x.2 ∈ W.derivatives)
    (i : ι) (z : ℂ) (hdom : z ∈ (L i).domain x.1.1 x.1.2)
    (hroom : ∃ j, z ∈ ((A.test i).geometry.room x.1.1 j).domain) :
    logPlusNorm (((L i).raw x.1.1 x.1.2).jet x.2 z) ≤
      product_terminal_boundAt (R := R) (hR := hR) T₁ T₂ hN₁ hN₂ hV L hS hW x hx := by
  let ν := castLeaf x.1.2 hx.2.1
  have hleaf : x.1.2 = PacketLabel.leaf m ν :=
    Hilbert16.PacketCalculus.packetLabel_eq_leaf' x.1.2 hx.2.1
  have hlabel : (x.1.1, PacketLabel.leaf m ν) ∈ indices := hleaf ▸ hx.1
  dsimp only [product_terminal_boundAt]
  let single := product_terminal_single_bound (R := R) (hR := hR) T₁ T₂ hN₁ hN₂ hV L hS hW
    x.1.1 ν hlabel x.2 hx.2.2
  have hbound := single.choose_spec.2
  change logPlusNorm (((L i).raw x.1.1 x.1.2).jet x.2 z) ≤ single.choose
  have hdomLeaf : z ∈ (L i).domain x.1.1 (PacketLabel.leaf m ν) := hleaf ▸ hdom
  rw [hleaf]
  exact hbound i z hdomLeaf hroom

private theorem product_terminal_factor_bound
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {V : PacketAtlas Tag F n b} {S : PacketRequest m n k b}
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p (π + π') R)
    (hV : V ∈ [T₁.atlas, T₂.atlas])
    (L : ∀ i, TailEvalOn S V (E i))
    {indices : Finset (Bool × PacketLabel m)}
    (hS : ∀ sign α, (sign, α) ∈ indices →
      (sign, α) ∈ pairedProductCutLabels T₁ T₂ R)
    (hW : (pairedProductLeafDemand T₁ T₂ hN₁ hN₂ R hR).Refines W) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (sign : Bool) (ν : Space m), (sign, PacketLabel.leaf m ν) ∈ indices →
        ∀ word ∈ W.derivatives, ∀ i z, z ∈ (L i).domain sign (PacketLabel.leaf m ν) →
          (∃ j, z ∈ ((A.test i).geometry.room sign j).domain) →
          logPlusNorm (((L i).raw sign (PacketLabel.leaf m ν)).jet word z) ≤ M := by
  classical
  let f : (Bool × PacketLabel m) × List (ComplexDerivativeSlot (n + k)) → ℝ := fun x =>
    if hx : x.1 ∈ indices ∧ x.1.2.1.val = m ∧ x.2 ∈ W.derivatives then
      product_terminal_boundAt (R := R) (hR := hR) T₁ T₂ hN₁ hN₂ hV L hS hW x hx
    else 0
  have hfNonneg : ∀ x, 0 ≤ f x := by
    intro x
    simp only [f]
    split_ifs with hx
    · exact product_terminal_boundAt_nonneg (R := R) (hR := hR) T₁ T₂ hN₁ hN₂ hV L hS hW x hx
    · exact le_rfl
  have hM : 0 ≤ ∑ x ∈ indices ×ˢ W.derivatives, f x :=
    Finset.sum_nonneg fun x hx => hfNonneg x
  refine ⟨∑ x ∈ indices ×ˢ W.derivatives, f x, hM, ?_⟩
  intro sign ν hlabel word hword i z hdom hroom
  let x := ((sign, PacketLabel.leaf m ν), word)
  have hx : x.1 ∈ indices ∧ x.1.2.1.val = m ∧ x.2 ∈ W.derivatives :=
    ⟨hlabel, by simp [x, PacketLabel.leaf], hword⟩
  have hlog := product_terminal_boundAt_spec (R := R) (hR := hR) T₁ T₂ hN₁ hN₂ hV L hS hW
    x hx i z hdom hroom
  have hfx : f x = product_terminal_boundAt (R := R) (hR := hR) T₁ T₂ hN₁ hN₂ hV L hS hW x hx := by
    dsimp only [f]
    rw [dif_pos hx]
  have hmem : x ∈ indices ×ˢ W.derivatives := Finset.mem_product.mpr ⟨hlabel, hword⟩
  have hsum := Finset.single_le_sum (f := f) (fun x hx => hfNonneg x) hmem
  exact hlog.trans (by rw [← hfx]; exact hsum)

private def productFactorTransitionRequest (left : Bool) (t : TransitionRequest m)
    (q : Space t.band.val × Space t.band.val) : TransitionRequest m :=
  ⟨t.sign, t.band, if left then q.1 else q.2,
    factorBudget T₁.atlas T₂.atlas left t q⟩

private theorem productFactorTransitionRequest_mem
    {R : PacketRequest m n k b} (left : Bool) {t : TransitionRequest m}
    (ht : t ∈ R.transitions) {q : Space t.band.val × Space t.band.val}
    (hq : q ∈ prodFiber T₁.atlas T₂.atlas t.sign t.band.castSucc t.prefixValues) :
    productFactorTransitionRequest T₁ T₂ left t q ∈
      (factorRequest T₁.atlas T₂.atlas left R).transitions := by
  classical
  unfold factorRequest productFactorTransitionRequest
  rw [List.mem_flatMap]
  refine ⟨t, ht, List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, ?_⟩⟩
  rfl

private theorem productFactorTransitionParent_demand
    {R W : PacketRequest m n k b} {T : PacketTest F n b W} (left : Bool)
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {q : Space t.band.val × Space t.band.val}
    (hq : q ∈ prodFiber T₁.atlas T₂.atlas t.sign t.band.castSucc t.prefixValues)
    {z : ℂ} (hz : z ∈ (T.geometry.room t.sign t.band).fringe) :
    T.MainDemandAt (tailRequested p (if left then π else π')
      (factorRequest T₁.atlas T₂.atlas left R))
      t.sign ⟨t.band.castSucc, if left then q.1 else q.2⟩ z :=
  Or.inr ⟨factorTransitionParentUse left t q,
    factorTransitionParentUse_mem T₁.atlas T₂.atlas left ht hq, rfl, rfl, rfl, Or.inl rfl, hz⟩

private theorem productFactorTransitionChildUse_mem
    {R : PacketRequest m n k b} (left : Bool)
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {q : Space t.band.val × Space t.band.val}
    (hq : q ∈ prodFiber T₁.atlas T₂.atlas t.sign t.band.castSucc t.prefixValues)
    {a : ℝ} (ha : a ∈ factorSourceChildren T₁.atlas T₂.atlas left t q) :
    (⟨t.sign, PacketLabel.child t.band (if left then q.1 else q.2) a,
      none, t.band, .fringe⟩ : PacketDomainUse m) ∈
      (factorRequest T₁.atlas T₂.atlas left R).domainUses := by
  apply List.mem_append_right
  unfold factorTransitionUses
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨q, Finset.mem_toList.mpr hq,
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩)⟩⟩

private theorem product_transitionWeightJet_eq_rateRepresentative
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T} (sign : Bool) (j : Fin m) (c : ℝ) (z : ℂ)
    (hz : z ∈ (T.geometry.room sign j).domain)
    (rate : (C.logarithm sign j j).Representative)
    (hrate : T.input z ∈ (C.logarithm sign j j).domain rate)
    (htag : (C.logarithm sign j j).tag rate = E.lift sign j)
    (word : List (ComplexDerivativeSlot (n + k))) :
    transitionWeightJet E sign j c word z =
      complexIndependentJet word
        (fun y => Complex.exp (-(c : ℂ) *
          Complex.exp ((C.logarithm sign j j).value rate y))) (T.input z) := by
  obtain ⟨U, room, hU, hzU, hroomLift, hcoverage⟩ :=
    Hilbert16.PacketCalculus.bandMonomial_local_coverage E sign j 0 z hz
  have hroom : T.input z ∈ room.domain := hcoverage z ⟨hzU, hz⟩
  let U' := room.domain ∩ (C.logarithm sign j j).domain rate
  have hU' : IsOpen U' := room.domain_open.inter ((C.logarithm sign j j).domain_open rate)
  have hzU' : T.input z ∈ U' := ⟨hroom, hrate⟩
  have hlogEq : ∀ y ∈ U',
      (C.logarithm sign j j).value (room.logarithm j) y =
        (C.logarithm sign j j).value rate y := by
    intro y hy
    exact (C.logarithm sign j j).overlap (room.logarithm j) rate
      ((room.logarithm_lift j).trans (hroomLift.trans htag.symm))
      ⟨((room.mem_domain y).mp hy.1).1 j, hy.2⟩
  have hnear : (fun y => Complex.exp (-(c : ℂ) * room.scaleValue j y)) =ᶠ[𝓝 (T.input z)]
      (fun y => Complex.exp (-(c : ℂ) *
        Complex.exp ((C.logarithm sign j j).value rate y))) := by
    apply Filter.eventually_of_mem (hU'.mem_nhds hzU')
    intro y hy
    change Complex.exp (-(c : ℂ) *
        Complex.exp ((C.logarithm sign j j).value (room.logarithm j) y)) =
      Complex.exp (-(c : ℂ) *
        Complex.exp ((C.logarithm sign j j).value rate y))
    exact congrArg (fun x => Complex.exp (-(c : ℂ) * Complex.exp x)) (hlogEq y hy)
  have hjetEq := (complexIndependentJet_eventuallyEq hnear word).self_of_nhds
  have hweight := Hilbert16.ExponentialMonomial.transitionWeightJet_eq_complexIndependentJet
    E sign j c word hz room hroom hroomLift
  calc
    transitionWeightJet E sign j c word z =
        complexIndependentJet word (fun y => Complex.exp (-(c : ℂ) * room.scaleValue j y))
          (T.input z) := hweight.symm
    _ = complexIndependentJet word
        (fun y => Complex.exp (-(c : ℂ) *
          Complex.exp ((C.logarithm sign j j).value rate y))) (T.input z) := hjetEq

private theorem product_normal_reachable_prefix
    {p : Fin m} {π : Space p.val} {V : PacketAtlas Tag F n b}
    (hN : NormalAtlas p π V) (sign : Bool) :
    reachableRawPrefix V.tree sign (Nat.le_of_lt p.isLt) π := by
  intro i
  have hj : i.val < m := lt_trans i.isLt p.isLt
  have hmem := hN.2 sign ⟨i.val, hj⟩ i.isLt
    (fun l : Fin i.val => π ⟨l.val, lt_trans l.isLt i.isLt⟩)
    (fun _ _ => congrArg π (Fin.ext rfl))
  exact hmem

private lemma product_liftedEvaluation_jet_cast
    {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g)
    {D : Set ℂ} {input : ℂ → ComplexSpace d} (Ev : LiftedEvaluation f D input) :
    (h ▸ Ev).jet = Ev.jet := by
  subst h
  rfl

private lemma product_liftedEvaluation_lift_cast
    {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g)
    {D : Set ℂ} {input : ℂ → ComplexSpace d} (Ev : LiftedEvaluation f D input) :
    (h ▸ Ev).lift = Ev.lift := by
  subst h
  rfl

private lemma product_liftedFunction_tag_cast
    {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g) (r : f.Representative) :
    g.tag (h ▸ r) = f.tag r := by
  subst h
  rfl

private lemma product_liftedFunction_domain_cast
    {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g) (r : f.Representative) :
    g.domain (h ▸ r) = f.domain r := by
  subst h
  rfl

private lemma product_liftedFunction_value_cast
    {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g) (r : f.Representative)
    (x : ComplexSpace d) :
    g.value (h ▸ r) x = f.value r x := by
  subst h
  rfl

private noncomputable def product_liftedFunction_rep_cast
    {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g) (r : f.Representative) :
    g.Representative :=
  cast (congrArg (fun F : LiftedFunction Tag d => F.Representative) h) r

private theorem product_liftedFunction_rep_cast_domain
    {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g) (r : f.Representative) :
    g.domain (product_liftedFunction_rep_cast h r) = f.domain r := by
  cases h
  rfl

private theorem product_liftedFunction_rep_cast_tag
    {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g) (r : f.Representative) :
    g.tag (product_liftedFunction_rep_cast h r) = f.tag r := by
  cases h
  rfl

private theorem product_liftedFunction_rep_cast_value
    {d : ℕ} {f g : LiftedFunction Tag d} (h : f = g) (r : f.Representative)
    (x : ComplexSpace d) :
    g.value (product_liftedFunction_rep_cast h r) x = f.value r x := by
  cases h
  rfl

private theorem product_fiber_root_unique
    {p : Fin m} {π π' : Space p.val} {V₁ V₂ : PacketAtlas Tag F n b}
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    (sign : Bool) {q : Space p.val × Space p.val}
    (hq : q ∈ prodFiber V₁ V₂ sign p.castSucc (π + π')) : q = (π, π') := by
  have hraw : q ∈ rawPrefixProductFiber V₁.tree V₂.tree sign
      (Nat.le_of_lt p.isLt) (π + π') := by
    simpa [prodFiber, rawProductFiberFinset, PacketAtlas.coefficientFamily] using
      (finite_rawPrefixProductFiber V₁.tree V₂.tree sign
        (Nat.le_of_lt p.isLt) (π + π')).mem_toFinset.mp hq
  have hleftReach : reachableRawPrefix V₁.tree sign (Nat.le_of_lt p.isLt) q.1 := hraw.1
  have hrightReach : reachableRawPrefix V₂.tree sign (Nat.le_of_lt p.isLt) q.2 := hraw.2.1
  have hleft : q.1 = π := by
    funext l
    let α : Space l.val := fun i => q.1 ⟨i.val, lt_trans i.isLt l.isLt⟩
    let lM : Fin m := ⟨l.val, lt_trans l.isLt p.isLt⟩
    have hOn := hN₁.1 sign lM α (q.1 l) (hleftReach l)
    have hcoord := hOn (Fin.last l.val) l.isLt
    simpa [OnPrefixPath, PacketLabel.child, Fin.snoc_last, lM] using hcoord
  have hright : q.2 = π' := by
    funext l
    let α : Space l.val := fun i => q.2 ⟨i.val, lt_trans i.isLt l.isLt⟩
    let lM : Fin m := ⟨l.val, lt_trans l.isLt p.isLt⟩
    have hOn := hN₂.1 sign lM α (q.2 l) (hrightReach l)
    have hcoord := hOn (Fin.last l.val) l.isLt
    simpa [OnPrefixPath, PacketLabel.child, Fin.snoc_last, lM] using hcoord
  exact Prod.ext hleft hright

private theorem product_root_fiber_sum
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)
    {S₁ S₂ : PacketRequest m n k b}
    (L₁ : ∀ i, TailEvalOn S₁ T₁.atlas (E i))
    (L₂ : ∀ i, TailEvalOn S₂ T₂.atlas (E i))
    (sign : Bool) (word : List (ComplexDerivativeSlot (n + k)))
    (i : ι) (z : ℂ) :
      (∑ q : RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
        sign p.castSucc (π + π'),
        ((wordSplits word).map fun qp =>
          ((L₁ i).raw sign ⟨p.castSucc, q.val.1⟩).jet qp.1 z *
            ((L₂ i).raw sign ⟨p.castSucc, q.val.2⟩).jet qp.2 z).sum) =
      ((wordSplits word).map fun qp =>
        ((L₁ i).raw sign ⟨p.castSucc, π⟩).jet qp.1 z *
          ((L₂ i).raw sign ⟨p.castSucc, π'⟩).jet qp.2 z).sum := by
  classical
  have hqroot : (π, π') ∈ prodFiber T₁.atlas T₂.atlas sign p.castSucc (π + π') := by
    have hleft := product_normal_reachable_prefix hN₁ sign
    have hright := product_normal_reachable_prefix hN₂ sign
    have hmem : (π, π') ∈ rawPrefixProductFiber T₁.atlas.tree T₂.atlas.tree sign
        (Nat.le_of_lt p.isLt) (π + π') := ⟨hleft, hright, rfl⟩
    simpa [prodFiber, rawProductFiberFinset, PacketAtlas.coefficientFamily] using
      (finite_rawPrefixProductFiber T₁.atlas.tree T₂.atlas.tree sign
        (Nat.le_of_lt p.isLt) (π + π')).mem_toFinset.mpr hmem
  let qroot : RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
      sign p.castSucc (π + π') := ⟨(π, π'), hqroot⟩
  apply Finset.sum_eq_single qroot
  · intro q hq hneq
    exact False.elim (hneq (Subtype.ext
      (product_fiber_root_unique hN₁ hN₂ sign q.property)))
  · intro hq
    exact False.elim (hq (Finset.mem_univ _))

private theorem product_nonroot_parent_jet_eq
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)
    {S₁ S₂ S : PacketRequest m n k b}
    (L₁ : ∀ i, TailEvalOn S₁ T₁.atlas (E i))
    (L₂ : ∀ i, TailEvalOn S₂ T₂.atlas (E i))
    (Lp : ∀ i, TailEvalOn S (productAtlas hN₁ hN₂) (E i))
    (hEval : ∀ i, ProductEvalSpec hN₁ hN₂ (L₁ i) (L₂ i) (Lp i))
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hne : (⟨j.castSucc, α⟩ : PacketLabel m) ≠ ⟨p.castSucc, π + π'⟩)
    (word : List (ComplexDerivativeSlot (n + k))) {i : ι} {z : ℂ}
    (hz : z ∈ (Lp i).domain sign ⟨j.castSucc, α⟩) :
    ((Lp i).raw sign ⟨j.castSucc, α⟩).jet word z =
      ∑ q : RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
          sign j.castSucc α,
        ((wordSplits word).map fun qp =>
          ((L₁ i).raw sign ⟨j.castSucc, q.val.1⟩).jet qp.1 z *
            ((L₂ i).raw sign ⟨j.castSucc, q.val.2⟩).jet qp.2 z).sum := by
  classical
  let A₁ := T₁.atlas.coefficientFamily
  let A₂ := T₂.atlas.coefficientFamily
  let Index := RawProductIndex A₁ A₂ sign j.castSucc α
  have hraw : (productAtlas hN₁ hN₂).raw sign ⟨j.castSucc, α⟩ =
      liftedRawProduct A₁ A₂ sign j.castSucc α :=
    (productAtlas_spec hN₁ hN₂).2.2 sign j.castSucc α hne
  let E₀ := (Lp i).raw sign ⟨j.castSucc, α⟩
  let E₁ : LiftedEvaluation (liftedRawProduct A₁ A₂ sign j.castSucc α)
      ((Lp i).domain sign ⟨j.castSucc, α⟩) (A.test i).input := hraw ▸ E₀
  have hjet : E₁.jet = E₀.jet := by
    exact product_liftedEvaluation_jet_cast hraw E₀
  have hlift : E₁.lift = E₀.lift := by
    exact product_liftedEvaluation_lift_cast hraw E₀
  obtain ⟨U, r, hU, hzU, htag, hlocal⟩ := E₁.locally_represented z hz
  have hx : (A.test i).input z ∈ (liftedRawProduct A₁ A₂ sign j.castSucc α).domain r :=
    (hlocal z ⟨hzU, hz⟩).1
  have hopen : IsOpen (r.domain) := r.domain_open
  have hrise : r.lift = E₁.lift := htag
  let f : Index → ComplexSpace (n + k) → ℂ := fun q y =>
    (A₁.raw sign ⟨j.castSucc, q.val.1⟩).value (r.left q) y *
      (A₂.raw sign ⟨j.castSucc, q.val.2⟩).value (r.right q) y
  have hfSmooth : ∀ q : Index, ContDiffOn ℝ (⊤ : ℕ∞) (f q) r.domain := by
    intro q
    exact (((A₁.raw sign ⟨j.castSucc, q.val.1⟩).smooth (r.left q)).mono
      (fun y hy => (r.mem_domain y).mp hy q |>.1)).mul
      (((A₂.raw sign ⟨j.castSucc, q.val.2⟩).smooth (r.right q)).mono
        (fun y hy => (r.mem_domain y).mp hy q |>.2))
  have hsumJet := Hilbert16.PacketCalculus.complexIndependentJet_finsum
    (Finset.univ : Finset Index) f r.domain hopen
    (fun q _ u y hy => Hilbert16.PacketCalculus.smooth_jets_differentiable
      (f q) r.domain hopen (by
        dsimp [f]
        exact (((A₁.raw sign ⟨j.castSucc, q.val.1⟩).smooth (r.left q)).mono
          (fun x hx => (r.mem_domain x).mp hx q |>.1)).mul
          (((A₂.raw sign ⟨j.castSucc, q.val.2⟩).smooth (r.right q)).mono
            (fun x hx => (r.mem_domain x).mp hx q |>.2))) u y hy)
    word ((A.test i).input z) hx
  have hmul (q : Index) : complexIndependentJet word (f q) ((A.test i).input z) =
      ((wordSplits word).map fun qp =>
        complexIndependentJet qp.1
            ((A₁.raw sign ⟨j.castSucc, q.val.1⟩).value (r.left q)) ((A.test i).input z) *
          complexIndependentJet qp.2
            ((A₂.raw sign ⟨j.castSucc, q.val.2⟩).value (r.right q)) ((A.test i).input z)).sum := by
    dsimp [f]
    exact Hilbert16.PacketCalculus.complexIndependentJet_mul_all_explicit word
      ((A₁.raw sign ⟨j.castSucc, q.val.1⟩).value (r.left q))
      ((A₂.raw sign ⟨j.castSucc, q.val.2⟩).value (r.right q)) r.domain hopen
      (fun u y hy => Hilbert16.PacketCalculus.smooth_jets_differentiable _ _ hopen
        (((A₁.raw sign ⟨j.castSucc, q.val.1⟩).smooth (r.left q)).mono
          (fun x hx => (r.mem_domain x).mp hx q |>.1)) u y hy)
      (fun u y hy => Hilbert16.PacketCalculus.smooth_jets_differentiable _ _ hopen
        (((A₂.raw sign ⟨j.castSucc, q.val.2⟩).smooth (r.right q)).mono
          (fun x hx => (r.mem_domain x).mp hx q |>.2)) u y hy)
      ((A.test i).input z) hx
  have htag₁ (q : Index) :
      (A₁.raw sign ⟨j.castSucc, q.val.1⟩).tag (r.left q) =
        ((L₁ i).raw sign ⟨j.castSucc, q.val.1⟩).lift := by
    calc
      _ = r.lift := r.left_lift q
      _ = E₁.lift := hrise
      _ = E₀.lift := hlift
      _ = (E i).lift sign j := (Lp i).lift sign j α
      _ = ((L₁ i).raw sign ⟨j.castSucc, q.val.1⟩).lift :=
        ((L₁ i).lift sign j q.val.1).symm
  have htag₂ (q : Index) :
      (A₂.raw sign ⟨j.castSucc, q.val.2⟩).tag (r.right q) =
        ((L₂ i).raw sign ⟨j.castSucc, q.val.2⟩).lift := by
    calc
      _ = r.lift := r.right_lift q
      _ = E₁.lift := hrise
      _ = E₀.lift := hlift
      _ = (E i).lift sign j := (Lp i).lift sign j α
      _ = ((L₂ i).raw sign ⟨j.castSucc, q.val.2⟩).lift :=
        ((L₂ i).lift sign j q.val.2).symm
  have hjet₁ (q : Index) (u : List (ComplexDerivativeSlot (n + k))) :
      complexIndependentJet u
          ((A₁.raw sign ⟨j.castSucc, q.val.1⟩).value (r.left q)) ((A.test i).input z) =
        ((L₁ i).raw sign ⟨j.castSucc, q.val.1⟩).jet u z := by
    have hfac := (hEval i).2.1 sign j.castSucc α hne z hz q.val q.property
    let leftAt : RepresentativeAt (A₁.raw sign ⟨j.castSucc, q.val.1⟩)
        ((L₁ i).raw sign ⟨j.castSucc, q.val.1⟩).lift ((A.test i).input z) :=
      ⟨r.left q, (r.mem_domain ((A.test i).input z)).mp hx q |>.1, htag₁ q⟩
    exact (Hilbert16.PacketCalculus.evaluation_jet_at_representative
      ((L₁ i).raw sign ⟨j.castSucc, q.val.1⟩) hfac.1 leftAt u).symm
  have hjet₂ (q : Index) (u : List (ComplexDerivativeSlot (n + k))) :
      complexIndependentJet u
          ((A₂.raw sign ⟨j.castSucc, q.val.2⟩).value (r.right q)) ((A.test i).input z) =
        ((L₂ i).raw sign ⟨j.castSucc, q.val.2⟩).jet u z := by
    have hfac := (hEval i).2.1 sign j.castSucc α hne z hz q.val q.property
    let rightAt : RepresentativeAt (A₂.raw sign ⟨j.castSucc, q.val.2⟩)
        ((L₂ i).raw sign ⟨j.castSucc, q.val.2⟩).lift ((A.test i).input z) :=
      ⟨r.right q, (r.mem_domain ((A.test i).input z)).mp hx q |>.2, htag₂ q⟩
    exact (Hilbert16.PacketCalculus.evaluation_jet_at_representative
      ((L₂ i).raw sign ⟨j.castSucc, q.val.2⟩) hfac.2 rightAt u).symm
  have hparent : E₀.jet word z =
      ∑ q : Index, ((wordSplits word).map fun qp =>
        ((L₁ i).raw sign ⟨j.castSucc, q.val.1⟩).jet qp.1 z *
          ((L₂ i).raw sign ⟨j.castSucc, q.val.2⟩).jet qp.2 z).sum := by
    rw [← hjet]
    rw [(hlocal z ⟨hzU, hz⟩).2 word]
    change complexIndependentJet word (r.value) ((A.test i).input z) = _
    have hident : r.value = fun y => ∑ q : Index, f q y := rfl
    rw [hident, hsumJet]
    apply Finset.sum_congr rfl
    intro q _
    rw [hmul q]
    apply congrArg List.sum
    apply List.map_congr_left
    intro qp _
    rw [hjet₁ q qp.1, hjet₂ q qp.2]
  exact hparent

private theorem product_factor_transition_parent_expansion
    {R : PacketRequest m n k b} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (left : Bool)
    (L : ∀ i, TailEvalOn (tailRequested p (if left then π else π')
      (factorRequest T₁.atlas T₂.atlas left R))
      (if left then T₁.atlas else T₂.atlas) (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {q : Space t.band.val × Space t.band.val}
    (hq : q ∈ prodFiber T₁.atlas T₂.atlas t.sign t.band.castSucc t.prefixValues)
    {Htr : RateThreshold m} {Ktr : ℝ}
    (tr : TailTransitionOn (tailRequested p (if left then π else π')
      (factorRequest T₁.atlas T₂.atlas left R))
      (if left then T₁.atlas else T₂.atlas) A E L
      (productFactorTransitionRequest T₁ T₂ left t q) Htr Ktr)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hword : word ∈ (factorRequest T₁.atlas T₂.atlas left R).derivatives)
    {i : ι} {z : ℂ} (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (covered : FactorReadsAt (L i) z)
    (hfloor : (A.test i).workingAnchor - R.backstep < z.re)
    (hReady : Htr.Ready (A.test i).path z.re) :
    ((L i).raw t.sign ⟨t.band.castSucc, if left then q.1 else q.2⟩).jet word z =
      tr.remainder i word z +
        ∑ a : tr.truncation.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
              ((L i).raw t.sign
                (PacketLabel.child t.band (if left then q.1 else q.2) a.val)).jet qp.2 z).sum := by
  classical
  let factorT := productFactorTransitionRequest T₁ T₂ left t q
  change ((L i).raw factorT.sign (⟨factorT.band.castSucc, factorT.prefixValues⟩ : PacketLabel m)).jet word z =
      tr.remainder i word z +
        ∑ a : tr.truncation.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) factorT.sign factorT.band a.val qp.1 z *
              ((L i).raw factorT.sign
                (PacketLabel.child factorT.band factorT.prefixValues a.val)).jet qp.2 z).sum
  let parentLabel : PacketLabel m := ⟨factorT.band.castSucc, factorT.prefixValues⟩
  let childLabel := fun a : tr.truncation.terms =>
    PacketLabel.child factorT.band factorT.prefixValues a.val
  have hparentDom : z ∈ (L i).domain t.sign parentLabel :=
    covered _ _ (productFactorTransitionParent_demand T₁ T₂ left ht hq hz)
  have hzFactor : z ∈ ((A.test i).geometry.room factorT.sign factorT.band).fringe := by
    simpa [factorT, productFactorTransitionRequest] using hz
  obtain ⟨U, parent, child, rate, hUopen, hUinput, hparentDomain,
      hparentTag, hchildData, hrateDomain, hrateTag, hrem⟩ := tr.local_remainder i z ⟨
        (A.test i).mem_ownerRegion_onTail (L i).room factorT.sign factorT.band .fringe hfloor hzFactor,
        hfloor.le, hReady⟩
  let x := (A.test i).input z
  let parentAt : RepresentativeAt ((if left then T₁.atlas else T₂.atlas).raw
      factorT.sign parentLabel) ((L i).raw factorT.sign parentLabel).lift x :=
    ⟨parent, hparentDomain hUinput,
      hparentTag.trans ((L i).lift factorT.sign factorT.band factorT.prefixValues).symm⟩
  have hparentJet := Hilbert16.PacketCalculus.evaluation_jet_at_representative
    ((L i).raw factorT.sign parentLabel) hparentDom parentAt word
  let termFn : ℝ → ComplexSpace (n + k) → ℂ := fun a y =>
    if ha : a ∈ tr.truncation.terms then
      Complex.exp (-(a : ℂ) * Complex.exp
        ((C.logarithm factorT.sign factorT.band factorT.band).value rate y)) *
        ((if left then T₁.atlas else T₂.atlas).raw factorT.sign
          (PacketLabel.child factorT.band factorT.prefixValues a)).value
          (child ⟨a, ha⟩) y
    else 0
  have htermSmooth : ∀ a, ∀ ha : a ∈ tr.truncation.terms,
      ContDiffOn ℝ (⊤ : ℕ∞) (termFn a) U := by
    intro a ha
    have hrateSmooth := (C.logarithm factorT.sign factorT.band factorT.band).smooth rate
    have hrateU := hrateSmooth.mono hrateDomain
    have hphase : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => Complex.exp (-(a : ℂ) * Complex.exp
          ((C.logarithm factorT.sign factorT.band factorT.band).value rate y))) U :=
      (contDiffOn_const.mul hrateU.cexp).cexp
    have hchildU := ((if left then T₁.atlas else T₂.atlas).raw factorT.sign
      (PacketLabel.child factorT.band factorT.prefixValues a)).smooth
      (child ⟨a, ha⟩) |>.mono (hchildData ⟨a, ha⟩).1
    simpa [termFn, ha] using hphase.mul hchildU
  let parentFn := ((if left then T₁.atlas else T₂.atlas).raw factorT.sign parentLabel).value parent
  have hparentSmooth : ContDiffOn ℝ (⊤ : ℕ∞) parentFn U :=
    (((if left then T₁.atlas else T₂.atlas).raw factorT.sign parentLabel).smooth parent).mono
      hparentDomain
  have hPdiff : ∀ u y, y ∈ U →
      DifferentiableAt ℝ (complexIndependentJet u parentFn) y := by
    intro u y hy
    exact Hilbert16.PacketCalculus.smooth_jets_differentiable
      parentFn U hUopen hparentSmooth
      u y hy
  have hFdiff : ∀ a, ∀ ha : a ∈ tr.truncation.terms, ∀ u y, y ∈ U →
      DifferentiableAt ℝ (complexIndependentJet u (termFn a)) y := by
    intro a ha u y hy
    exact Hilbert16.PacketCalculus.smooth_jets_differentiable (termFn a) U hUopen
      (htermSmooth a ha) u y hy
  have hparentJet' :
      ((L i).raw factorT.sign parentLabel).jet word z =
        complexIndependentJet word
          parentFn x :=
    hparentJet
  have htermSum : ∀ y,
      (∑ a : tr.truncation.terms,
        Complex.exp (-(a.val : ℂ) * Complex.exp
          ((C.logarithm factorT.sign factorT.band factorT.band).value rate y)) *
          ((if left then T₁.atlas else T₂.atlas).raw factorT.sign (childLabel a)).value
            (child a) y) =
        ∑ a ∈ tr.truncation.terms, termFn a y := by
    intro y
    calc
      (∑ a : tr.truncation.terms,
          Complex.exp (-(a.val : ℂ) * Complex.exp
            ((C.logarithm factorT.sign factorT.band factorT.band).value rate y)) *
            ((if left then T₁.atlas else T₂.atlas).raw factorT.sign (childLabel a)).value
              (child a) y) =
          ∑ a ∈ tr.truncation.terms.attach,
            Complex.exp (-(a.1 : ℂ) * Complex.exp
              ((C.logarithm factorT.sign factorT.band factorT.band).value rate y)) *
              ((if left then T₁.atlas else T₂.atlas).raw factorT.sign
                (PacketLabel.child factorT.band factorT.prefixValues a.1)).value
                (child a) y := by
            rw [Finset.univ_eq_attach]
      _ = ∑ a ∈ tr.truncation.terms,
            (if ha : a ∈ tr.truncation.terms then termFn a y else 0) := by
            rw [← Finset.sum_attach (s := tr.truncation.terms)]
            apply Finset.sum_congr rfl
            intro a ha
            simp [termFn, ha]
      _ = ∑ a ∈ tr.truncation.terms, termFn a y := by
            apply Finset.sum_congr rfl
            intro a ha
            simp [termFn, ha]
  have hrem' : tr.remainder i word z =
      complexIndependentJet word
        (fun y => parentFn y - ∑ a ∈ tr.truncation.terms, termFn a y) x := by
    rw [hrem word]
    congr 1
    funext y
    rw [htermSum]
  have hremExpand : tr.remainder i word z =
      complexIndependentJet word parentFn x -
        ∑ a ∈ tr.truncation.terms, complexIndependentJet word (termFn a) x := by
    rw [hrem', Hilbert16.PacketCalculus.remainder_jet_expand parentFn
      tr.truncation.terms termFn word U hUopen hPdiff
      (fun a ha u y hy => hFdiff a ha u y hy) x hUinput]
  have htermJet : ∀ a : tr.truncation.terms,
      complexIndependentJet word (termFn a.val) x =
        ((wordSplits word).map fun qp =>
          transitionWeightJet (E i) factorT.sign factorT.band a.val qp.1 z *
            ((L i).raw factorT.sign (childLabel a)).jet qp.2 z).sum := by
    intro a
    let aReal := a.val
    let wf : ComplexSpace (n + k) → ℂ := fun y =>
      Complex.exp (-(a.val : ℂ) * Complex.exp
        ((C.logarithm factorT.sign factorT.band factorT.band).value rate y))
    let cf : ComplexSpace (n + k) → ℂ := fun y =>
      ((if left then T₁.atlas else T₂.atlas).raw factorT.sign (childLabel a)).value (child a) y
    have hwfSmooth : ContDiffOn ℝ (⊤ : ℕ∞) wf U := by
      dsimp [wf]
      exact (contDiffOn_const.mul
        (((C.logarithm factorT.sign factorT.band factorT.band).smooth rate).mono hrateDomain).cexp).cexp
    have hcfSmooth : ContDiffOn ℝ (⊤ : ℕ∞) cf U := by
      dsimp [cf]
      exact (((if left then T₁.atlas else T₂.atlas).raw factorT.sign (childLabel a)).smooth
        (child a)).mono (hchildData a).1
    have hwfDiff : ∀ u y, y ∈ U → DifferentiableAt ℝ (complexIndependentJet u wf) y :=
      fun u y hy => Hilbert16.PacketCalculus.smooth_jets_differentiable wf U hUopen
        hwfSmooth u y hy
    have hcfDiff : ∀ u y, y ∈ U → DifferentiableAt ℝ (complexIndependentJet u cf) y :=
      fun u y hy => Hilbert16.PacketCalculus.smooth_jets_differentiable cf U hUopen
        hcfSmooth u y hy
    have hmulJet := Hilbert16.PacketCalculus.complexIndependentJet_mul_all_explicit
      word wf cf U hUopen hwfDiff hcfDiff x hUinput
    have hweightEq := fun u => product_transitionWeightJet_eq_rateRepresentative
      factorT.sign factorT.band a.val z hzFactor.1 rate (hrateDomain hUinput) hrateTag u
    have hchildEval : ∀ u,
        ((L i).raw factorT.sign (childLabel a)).jet u z =
          complexIndependentJet u cf x := by
      intro u
      have hcut : a.val ∈ factorSourceChildren T₁.atlas T₂.atlas left t q := by
        have hsub := Hilbert16.PacketCalculus.SourceAlgebra.truncation_terms_subset_source
          tr.truncation tr.truncation_terms
        cases left with
        | false =>
            simpa [factorSourceChildren, factorT, productFactorTransitionRequest] using hsub a.property
        | true =>
            simpa [factorSourceChildren, factorT, productFactorTransitionRequest] using hsub a.property
      let udom : PacketDomainUse m :=
        ⟨factorT.sign, childLabel a, none, factorT.band, .fringe⟩
      have hudom : udom ∈ (tailRequested p (if left then π else π')
          (factorRequest T₁.atlas T₂.atlas left R)).domainUses := by
        exact productFactorTransitionChildUse_mem T₁ T₂ left ht hq hcut
      have hguard : udom.owner.val + 1 = udom.label.1.val ∧ udom.region = .fringe := by
        exact ⟨by simp [udom, childLabel, PacketLabel.child, factorT,
          productFactorTransitionRequest], rfl⟩
      have hdomChild : z ∈ (L i).domain factorT.sign (childLabel a) :=
        covered _ _ (Or.inr ⟨udom, hudom, rfl, rfl, rfl, Or.inr (Or.inl hguard), hzFactor⟩)
      let hrep : RepresentativeAt ((if left then T₁.atlas else T₂.atlas).raw
          factorT.sign (childLabel a)) ((L i).raw factorT.sign (childLabel a)).lift x :=
        ⟨child a, (hchildData a).1 hUinput, (hchildData a).2⟩
      have hEval := Hilbert16.PacketCalculus.evaluation_jet_at_representative
        ((L i).raw factorT.sign (childLabel a)) hdomChild hrep u
      simpa [cf, x, hrep] using hEval
    calc
      complexIndependentJet word (termFn a.val) x =
          complexIndependentJet word (fun y => wf y * cf y) x := by
        have hfun : termFn a.val = (fun y => wf y * cf y) := by
          funext y
          simp [termFn, wf, cf, childLabel, a.property]
        rw [hfun]
      _ = ((wordSplits word).map fun qp =>
            complexIndependentJet qp.1 wf x * complexIndependentJet qp.2 cf x).sum :=
          hmulJet
      _ = _ := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro qp hqp
        rw [(hweightEq qp.1).symm, (hchildEval qp.2).symm]
  have hsumTerm :
      (∑ a ∈ tr.truncation.terms, complexIndependentJet word (termFn a) x) =
        ∑ a : tr.truncation.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) factorT.sign factorT.band a.val qp.1 z *
              ((L i).raw factorT.sign (childLabel a)).jet qp.2 z).sum := by
    rw [← Finset.sum_attach (s := tr.truncation.terms)]
    apply Finset.sum_congr rfl
    intro a ha
    exact htermJet a
  calc
    ((L i).raw factorT.sign parentLabel).jet word z =
        complexIndependentJet word
          parentFn x :=
      hparentJet'
    _ = tr.remainder i word z +
        ∑ a : tr.truncation.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) factorT.sign factorT.band a.val qp.1 z *
              ((L i).raw factorT.sign (childLabel a)).jet qp.2 z).sum := by
      rw [← hsumTerm, hremExpand]
      exact (sub_add_cancel _ _).symm

private theorem productFactorTransitionChild_cut_mem
    {R : PacketRequest m n k b} (left : Bool) {t : TransitionRequest m}
    (ht : t ∈ R.transitions) {q : Space t.band.val × Space t.band.val}
    (hq : q ∈ prodFiber T₁.atlas T₂.atlas t.sign t.band.castSucc t.prefixValues)
    {a : ℝ} (ha : a ∈ factorSourceChildren T₁.atlas T₂.atlas left t q) :
    (t.sign, PacketLabel.child t.band (if left then q.1 else q.2) a) ∈
      factorCutLabels T₁.atlas T₂.atlas left p (if left then π else π') R := by
  classical
  unfold factorCutLabels tailRequested
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  unfold factorTransitionLabels
  rw [List.mem_toFinset]
  apply List.mem_flatMap.mpr
  refine ⟨t, ht, ?_⟩
  rw [List.mem_append]
  right
  rw [List.mem_flatMap]
  refine ⟨q, Finset.mem_toList.mpr hq, ?_⟩
  rw [List.mem_map]
  exact ⟨a, Finset.mem_toList.mpr ha, rfl⟩

private theorem productFactorTransitionChild_domain
    {R : PacketRequest m n k b} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (left : Bool)
    (L : ∀ i, TailEvalOn (tailRequested p (if left then π else π')
      (factorRequest T₁.atlas T₂.atlas left R))
      (if left then T₁.atlas else T₂.atlas) (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {q : Space t.band.val × Space t.band.val}
    (hq : q ∈ prodFiber T₁.atlas T₂.atlas t.sign t.band.castSucc t.prefixValues)
    {H : RateThreshold m} {K : ℝ}
    (tr : TailTransitionOn (tailRequested p (if left then π else π')
      (factorRequest T₁.atlas T₂.atlas left R))
      (if left then T₁.atlas else T₂.atlas) A E L
      (productFactorTransitionRequest T₁ T₂ left t q) H K)
    {a : ℝ} (ha : a ∈ tr.truncation.terms) {i : ι} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (covered : FactorReadsAt (L i) z) :
    a ∈ factorSourceChildren T₁.atlas T₂.atlas left t q ∧
      z ∈ (L i).domain t.sign
        (PacketLabel.child t.band (if left then q.1 else q.2) a) := by
  classical
  have hcut : a ∈ factorSourceChildren T₁.atlas T₂.atlas left t q := by
    cases left with
    | false =>
        have hsub := Hilbert16.PacketCalculus.SourceAlgebra.truncation_terms_subset_source
          tr.truncation tr.truncation_terms
        simpa [factorSourceChildren, productFactorTransitionRequest] using hsub ha
    | true =>
        have hsub := Hilbert16.PacketCalculus.SourceAlgebra.truncation_terms_subset_source
          tr.truncation tr.truncation_terms
        simpa [factorSourceChildren, productFactorTransitionRequest] using hsub ha
  let u : PacketDomainUse m :=
    ⟨t.sign, PacketLabel.child t.band (if left then q.1 else q.2) a, none, t.band, .fringe⟩
  have hu : u ∈ (tailRequested p (if left then π else π')
      (factorRequest T₁.atlas T₂.atlas left R)).domainUses := by
    exact productFactorTransitionChildUse_mem T₁ T₂ left ht hq hcut
  have hguard : u.owner.val + 1 = u.label.1.val ∧ u.region = .fringe := by
    exact ⟨by simp [u, PacketLabel.child], rfl⟩
  exact ⟨hcut, covered _ _ (Or.inr ⟨u, hu, rfl, rfl, rfl, Or.inr (Or.inl hguard), hz⟩)⟩

private structure ProductFactorLocalData
    {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, TailEvalOn S V (E i)} {t : TransitionRequest m}
    {H : RateThreshold m} {K : ℝ}
    (tr : TailTransitionOn S V A E L t H K) (i : ι) (z : ℂ)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe) where
  region : Set (ComplexSpace (n + k))
  parent : (V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).Representative
  child : ∀ a : tr.truncation.terms,
    (V.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).Representative
  rate : (C.logarithm t.sign t.band t.band).Representative
  region_open : IsOpen region
  input_mem : (A.test i).input z ∈ region
  parent_domain : region ⊆
    (V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).domain parent
  parent_tag : (V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).tag parent = (E i).lift t.sign t.band
  child_data : ∀ a, region ⊆
      (V.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).domain (child a) ∧
    (V.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).tag (child a) =
      ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift
  rate_domain : region ⊆ (C.logarithm t.sign t.band t.band).domain rate
  rate_tag : (C.logarithm t.sign t.band t.band).tag rate = (E i).lift t.sign t.band
  remainder_eq : ∀ word, tr.remainder i word z = complexIndependentJet word
      (fun x => (V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value parent x -
        ∑ a : tr.truncation.terms,
          Complex.exp (-(a.val : ℂ) * Complex.exp
            ((C.logarithm t.sign t.band t.band).value rate x)) *
            (V.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).value
              (child a) x) ((A.test i).input z)

private structure ProductTransitionLocalWitness
    {S W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {V : PacketAtlas Tag F n b} {L : ∀ i, TailEvalOn S V (E i)}
    (t : TransitionRequest m)
    (τ : PrefixTruncation V.tree t.sign t.band t.prefixValues t.budget)
    (i : ι) (z : ℂ)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe) where
  region : Set (ComplexSpace (n + k))
  parent : (V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).Representative
  child : ∀ a : τ.terms,
    (V.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).Representative
  rate : (C.logarithm t.sign t.band t.band).Representative
  region_open : IsOpen region
  input_mem : (A.test i).input z ∈ region
  parent_domain : region ⊆
    (V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).domain parent
  parent_tag : (V.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).tag parent = (E i).lift t.sign t.band
  child_data : ∀ a, region ⊆
      (V.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).domain (child a) ∧
    (V.raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).tag (child a) =
      ((L i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift
  rate_domain : region ⊆ (C.logarithm t.sign t.band t.band).domain rate
  rate_tag : (C.logarithm t.sign t.band t.band).tag rate = (E i).lift t.sign t.band

private noncomputable def productChildLift
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (E : PacketEvaluation C T) (sign : Bool) (band : Fin m) : Tag :=
  if h : band.val + 1 < m then E.lift sign ⟨band.val + 1, h⟩ else E.terminalLift sign

private theorem tailEvalOn_child_lift
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {E : PacketEvaluation C T} (L : TailEvalOn S V E)
    (sign : Bool) (band : Fin m) (pref : Space band.val) (a : ℝ) :
    (L.raw sign (PacketLabel.child band pref a)).lift = productChildLift E sign band := by
  by_cases hnext : band.val + 1 < m
  · let next : Fin m := ⟨band.val + 1, hnext⟩
    have hlabel : PacketLabel.child band pref a =
        ⟨next.castSucc, Fin.snoc pref a⟩ := by
      apply Sigma.ext
      · apply Fin.ext
        rfl
      · rfl
    rw [hlabel, L.lift]
    simp [productChildLift, hnext, next]
  · have hlast : band.val + 1 = m := by omega
    let ν := castLeaf (PacketLabel.child band pref a) hlast
    have hleaf : PacketLabel.child band pref a = PacketLabel.leaf m ν :=
      Hilbert16.PacketCalculus.packetLabel_eq_leaf' _ hlast
    rw [hleaf, L.terminal_lift]
    simp [productChildLift, hnext, ν]

private noncomputable def productFactorLocalData
    {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, TailEvalOn S V (E i)} {t : TransitionRequest m}
    {H : RateThreshold m} {K : ℝ}
    (tr : TailTransitionOn S V A E L t H K) (i : ι) (z : ℂ)
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hw : (A.test i).workingAnchor - S.backstep < z.re ∧ H.Ready (A.test i).path z.re) :
    ProductFactorLocalData tr i z hz := by
  exact Classical.choice (by
    obtain ⟨region, parent, child, rate, hopen, hinput, hparent, hparentTag,
        hchild, hrate, hrateTag, hrem⟩ := tr.local_remainder i z ⟨
          (A.test i).mem_ownerRegion_onTail (L i).room t.sign t.band .fringe hw.1 hz,
          hw.1.le, hw.2⟩
    exact ⟨{
      region := region
      parent := parent
      child := child
      rate := rate
      region_open := hopen
      input_mem := hinput
      parent_domain := hparent
      parent_tag := hparentTag
      child_data := hchild
      rate_domain := hrate
      rate_tag := hrateTag
      remainder_eq := hrem }⟩)

private def productEvaluation_restrictPoint
    {d : ℕ} {g₀ : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (Ev : LiftedEvaluation g₀ D input)
    (z : ℂ) (hz : z ∈ D) : LiftedEvaluation g₀ ({z} : Set ℂ) input where
  lift := Ev.lift
  jet := Ev.jet
  locally_represented := by
    intro w hw
    have hwz : w = z := Set.mem_singleton_iff.mp hw
    subst w
    obtain ⟨U, r, hU, hzU, htag, hlocal⟩ := Ev.locally_represented z hz
    refine ⟨U, r, hU, hzU, htag, ?_⟩
    intro y hy
    have hyz : y = z := Set.mem_singleton_iff.mp hy.2
    subst y
    exact hlocal z ⟨hy.1, hz⟩

private theorem product_rawProductRepresentative_jet
    {A₁ A₂ : RawCoefficientFamily Tag m n k b}
    {D₁ D₂ : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val)
    (left : ∀ q : RawProductIndex A₁ A₂ sign d μ,
      LiftedEvaluation (A₁.raw sign ⟨d, q.val.1⟩) D₁ input)
    (right : ∀ q : RawProductIndex A₁ A₂ sign d μ,
      LiftedEvaluation (A₂.raw sign ⟨d, q.val.2⟩) D₂ input)
    (lift : Tag)
    (hleft : ∀ q, (left q).lift = lift) (hright : ∀ q, (right q).lift = lift)
    (r : RawProductRepresentative A₁ A₂ sign d μ)
    (hrlift : r.lift = lift)
    {z : ℂ} (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂)
    (hx : input z ∈ r.domain)
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word (RawProductRepresentative.value r) (input z) =
      ∑ q : RawProductIndex A₁ A₂ sign d μ,
        ((wordSplits word).map fun qp =>
          (left q).jet qp.1 z * (right q).jet qp.2 z).sum := by
  classical
  let leftPoint : ∀ q : RawProductIndex A₁ A₂ sign d μ,
      LiftedEvaluation (A₁.raw sign ⟨d, q.val.1⟩) ({z} : Set ℂ) input :=
    fun q => productEvaluation_restrictPoint (left q) z hz₁
  let rightPoint : ∀ q : RawProductIndex A₁ A₂ sign d μ,
      LiftedEvaluation (A₂.raw sign ⟨d, q.val.2⟩) ({z} : Set ℂ) input :=
    fun q => productEvaluation_restrictPoint (right q) z hz₂
  have hleftPoint : ∀ q, (leftPoint q).lift = lift := hleft
  have hrightPoint : ∀ q, (rightPoint q).lift = lift := hright
  let Ev := Hilbert16.PacketCalculus.rawProductEvaluation A₁ A₂ sign d μ
    ({z} : Set ℂ) input lift leftPoint rightPoint hleftPoint hrightPoint
  have hjet := Hilbert16.PacketCalculus.evaluation_jet_at_representative
    Ev (by simp) (⟨r, hx, hrlift⟩ : RepresentativeAt
      (liftedRawProduct A₁ A₂ sign d μ) lift (input z)) word
  have hformula := Hilbert16.PacketCalculus.rawProductEvaluation_jet_eq
    (A := A₁) (B := A₂) sign d μ ({z} : Set ℂ) input lift leftPoint rightPoint
    hleftPoint hrightPoint word z (by simp)
  calc
    complexIndependentJet word (RawProductRepresentative.value r) (input z) = Ev.jet word z :=
      hjet.symm
    _ = ∑ q : RawProductIndex A₁ A₂ sign d μ,
        ((wordSplits word).map fun qp =>
          (left q).jet qp.1 z * (right q).jet qp.2 z).sum := by
      simpa [Ev, leftPoint, rightPoint, productEvaluation_restrictPoint] using hformula

private theorem product_liftedMulRepresentative_jet
    {f g : LiftedFunction Tag (n + k)} {D₁ D₂ : Set ℂ}
    {input : ℂ → ComplexSpace (n + k)}
    (left : LiftedEvaluation f D₁ input) (right : LiftedEvaluation g D₂ input)
    (lift : Tag) (hleft : left.lift = lift) (hright : right.lift = lift)
    (r : AddRep f g) (hrlift : r.lift = lift)
    {z : ℂ} (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂)
    (hx : input z ∈ (liftedMul f g).domain r) (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word ((liftedMul f g).value r) (input z) =
      ((wordSplits word).map fun qp =>
        left.jet qp.1 z * right.jet qp.2 z).sum := by
  classical
  have hx' : input z ∈ f.domain r.repF ∧ input z ∈ g.domain r.repG := by
    change input z ∈ f.domain r.repF ∧ input z ∈ g.domain r.repG at hx
    exact hx
  let rF : RepresentativeAt f left.lift (input z) :=
    ⟨r.repF, hx'.1, r.coherentF.trans (hrlift.trans hleft.symm)⟩
  let rG : RepresentativeAt g right.lift (input z) :=
    ⟨r.repG, hx'.2, r.coherentG.trans (hrlift.trans hright.symm)⟩
  have hjetF (u : List (ComplexDerivativeSlot (n + k))) :
      left.jet u z = complexIndependentJet u (f.value r.repF) (input z) :=
    Hilbert16.PacketCalculus.evaluation_jet_at_representative
      left hz₁ rF u
  have hjetG (u : List (ComplexDerivativeSlot (n + k))) :
      right.jet u z = complexIndependentJet u (g.value r.repG) (input z) :=
    Hilbert16.PacketCalculus.evaluation_jet_at_representative
      right hz₂ rG u
  have hopen : IsOpen ((liftedMul f g).domain r) := (liftedMul f g).domain_open r
  have hFsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (f.value r.repF) ((liftedMul f g).domain r) :=
    (f.smooth r.repF).mono Set.inter_subset_left
  have hGsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (g.value r.repG) ((liftedMul f g).domain r) :=
    (g.smooth r.repG).mono Set.inter_subset_right
  have hmul := Hilbert16.PacketCalculus.complexIndependentJet_mul_all_explicit
    word (f.value r.repF) (g.value r.repG) ((liftedMul f g).domain r) hopen
    (fun u y hy => Hilbert16.PacketCalculus.smooth_jets_differentiable
      (f.value r.repF) _ hopen hFsmooth u y hy)
    (fun u y hy => Hilbert16.PacketCalculus.smooth_jets_differentiable
      (g.value r.repG) _ hopen hGsmooth u y hy)
    (input z) hx
  have hident : (liftedMul f g).value r = fun y => f.value r.repF y * g.value r.repG y := rfl
  rw [hident, hmul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro qp _
  rw [← hjetF qp.1, ← hjetG qp.2]

private theorem productTransition_factor_coverage
    {t : TransitionRequest m} (c : ℝ)
    (hc : c ∈ (sourcePrefixTruncation (rawProductTree T₁.atlas.tree T₂.atlas.tree)
      t.sign t.band t.prefixValues t.budget).terms)
    (u : RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
      t.sign (nextLevel t.band) (Fin.snoc t.prefixValues c)) :
    (Fin.init u.val.1, Fin.init u.val.2) ∈
        prodFiber T₁.atlas T₂.atlas t.sign t.band.castSucc t.prefixValues ∧
      u.val.1 (Fin.last t.band.val) ∈
        factorSourceChildren T₁.atlas T₂.atlas true t
          (Fin.init u.val.1, Fin.init u.val.2) ∧
      u.val.1 (Fin.last t.band.val) <
        factorBudget T₁.atlas T₂.atlas true t (Fin.init u.val.1, Fin.init u.val.2) ∧
      u.val.2 (Fin.last t.band.val) ∈
        factorSourceChildren T₁.atlas T₂.atlas false t
          (Fin.init u.val.1, Fin.init u.val.2) ∧
      u.val.2 (Fin.last t.band.val) <
        factorBudget T₁.atlas T₂.atlas false t (Fin.init u.val.1, Fin.init u.val.2) := by
  classical
  have hu : reachableRawPrefix T₁.atlas.tree t.sign
        (Nat.le_of_lt_succ (nextLevel t.band).isLt) u.val.1 ∧
      reachableRawPrefix T₂.atlas.tree t.sign
        (Nat.le_of_lt_succ (nextLevel t.band).isLt) u.val.2 ∧
      u.val.1 + u.val.2 = Fin.snoc t.prefixValues c := by
    have hraw := Hilbert16.PacketCalculus.rawProductIndex_mem
      T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily t.sign
      (nextLevel t.band) (Fin.snoc t.prefixValues c) u
    rcases hraw with ⟨hleft, hright, hsum⟩
    exact ⟨by simpa [PacketAtlas.coefficientFamily] using hleft,
      by simpa [PacketAtlas.coefficientFamily] using hright, hsum⟩
  obtain ⟨huL, huR, huSum⟩ := hu
  have hinit : (Fin.init u.val.1, Fin.init u.val.2) ∈
      prodFiber T₁.atlas T₂.atlas t.sign t.band.castSucc t.prefixValues := by
    simp only [prodFiber, rawProductFiberFinset, Set.Finite.mem_toFinset,
      rawPrefixProductFiber]
    refine ⟨reachableRawPrefix_init T₁.atlas.tree t.sign huL,
      reachableRawPrefix_init T₂.atlas.tree t.sign huR, ?_⟩
    funext i
    have h := congrFun huSum i.castSucc
    rw [Fin.snoc_castSucc] at h
    exact h
  have hlastL : u.val.1 (Fin.last t.band.val) ∈
      T₁.atlas.tree.children t.sign t.band (Fin.init u.val.1) :=
    reachableRawPrefix_last T₁.atlas.tree t.sign huL
  have hlastR : u.val.2 (Fin.last t.band.val) ∈
      T₂.atlas.tree.children t.sign t.band (Fin.init u.val.2) :=
    reachableRawPrefix_last T₂.atlas.tree t.sign huR
  have hsumLast : u.val.1 (Fin.last t.band.val) + u.val.2 (Fin.last t.band.val) = c := by
    have h := congrFun huSum (Fin.last t.band.val)
    rw [Fin.snoc_last] at h
    exact h
  have hcLt : c < max 0 t.budget + 1 :=
    (((sourcePrefixTruncation (rawProductTree T₁.atlas.tree T₂.atlas.tree)
      t.sign t.band t.prefixValues t.budget).exact_terms c).mp hc).2
  let lowerL := childLowerBound T₂.atlas.tree t.sign t.band (Fin.init u.val.2)
  let lowerR := childLowerBound T₁.atlas.tree t.sign t.band (Fin.init u.val.1)
  have hlowerL : lowerL ≤ u.val.2 (Fin.last t.band.val) :=
    childLowerBound_le T₂.atlas.tree t.sign t.band (Fin.init u.val.2) hlastR
  have hlowerR : lowerR ≤ u.val.1 (Fin.last t.band.val) :=
    childLowerBound_le T₁.atlas.tree t.sign t.band (Fin.init u.val.1) hlastL
  have hminL : min 0 lowerL ≤ u.val.2 (Fin.last t.band.val) :=
    (min_le_right 0 lowerL).trans hlowerL
  have hminR : min 0 lowerR ≤ u.val.1 (Fin.last t.band.val) :=
    (min_le_right 0 lowerR).trans hlowerR
  have hbudgetL : u.val.1 (Fin.last t.band.val) <
      max 0 t.budget - min 0 lowerL + 1 := by
    nlinarith
  have hbudgetR : u.val.2 (Fin.last t.band.val) <
      max 0 t.budget - min 0 lowerR + 1 := by
    nlinarith
  have hfactorL : u.val.1 (Fin.last t.band.val) <
      max 0 (max 0 t.budget - min 0 lowerL + 1) + 1 := by
    have htop : max 0 t.budget - min 0 lowerL + 1 ≤
        max 0 (max 0 t.budget - min 0 lowerL + 1) := le_max_right _ _
    linarith
  have hfactorR : u.val.2 (Fin.last t.band.val) <
      max 0 (max 0 t.budget - min 0 lowerR + 1) + 1 := by
    have htop : max 0 t.budget - min 0 lowerR + 1 ≤
        max 0 (max 0 t.budget - min 0 lowerR + 1) := le_max_right _ _
    linarith
  have htermL : u.val.1 (Fin.last t.band.val) ∈
      (sourcePrefixTruncation T₁.atlas.tree t.sign t.band (Fin.init u.val.1)
        (max 0 t.budget - min 0 lowerL + 1)).terms :=
    ((sourcePrefixTruncation T₁.atlas.tree t.sign t.band (Fin.init u.val.1)
      (max 0 t.budget - min 0 lowerL + 1)).exact_terms _).mpr ⟨hlastL, hfactorL⟩
  have htermR : u.val.2 (Fin.last t.band.val) ∈
      (sourcePrefixTruncation T₂.atlas.tree t.sign t.band (Fin.init u.val.2)
        (max 0 t.budget - min 0 lowerR + 1)).terms :=
    ((sourcePrefixTruncation T₂.atlas.tree t.sign t.band (Fin.init u.val.2)
      (max 0 t.budget - min 0 lowerR + 1)).exact_terms _).mpr ⟨hlastR, hfactorR⟩
  refine ⟨hinit, ?_, ?_, ?_, ?_⟩
  · simpa [factorSourceChildren, factorBudget, lowerL] using htermL
  · simpa [factorBudget, lowerL] using hbudgetL
  · simpa [factorSourceChildren, factorBudget, lowerR] using htermR
  · simpa [factorBudget, lowerR] using hbudgetR

private theorem product_factor_transition_contains_source_child
    {R : PacketRequest m n k b} (left : Bool) {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, TailEvalOn (tailRequested p (if left then π else π')
      (factorRequest T₁.atlas T₂.atlas left R))
      (if left then T₁.atlas else T₂.atlas) (E i)}
    {t : TransitionRequest m}
    (ht : t ∈ R.transitions) {q : Space t.band.val × Space t.band.val}
    (hq : q ∈ prodFiber T₁.atlas T₂.atlas t.sign t.band.castSucc t.prefixValues)
    {H : RateThreshold m} {K : ℝ}
    (tr : TailTransitionOn (tailRequested p (if left then π else π')
      (factorRequest T₁.atlas T₂.atlas left R))
      (if left then T₁.atlas else T₂.atlas) A E L
      (productFactorTransitionRequest T₁ T₂ left t q) H K)
    {a : ℝ} (ha : a ∈ factorSourceChildren T₁.atlas T₂.atlas left t q)
    (hbudget : a < factorBudget T₁.atlas T₂.atlas left t q) :
    a ∈ tr.truncation.terms := by
  have hsource := ((sourcePrefixTruncation
    (if left then T₁.atlas.tree else T₂.atlas.tree) t.sign t.band
    (if left then q.1 else q.2) (factorBudget T₁.atlas T₂.atlas left t q)).exact_terms a).mp
    (by simpa [factorSourceChildren] using ha)
  have hcut : a < tr.truncation.cutoff := by
    have hbudget' : a < (productFactorTransitionRequest T₁ T₂ left t q).budget := by
      simpa [productFactorTransitionRequest] using hbudget
    exact hbudget'.trans tr.truncation.deeper
  have hterms : a ∈ tr.truncation.terms := by
    apply (tr.truncation.exact_terms a).mpr
    refine ⟨?_, hcut⟩
    cases left with
    | false =>
        simpa [productFactorTransitionRequest] using hsource.1
    | true =>
        simpa [productFactorTransitionRequest] using hsource.1
  exact hterms

private noncomputable def product_factor_child_raw_rep
    {R W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L₁ : ∀ i, TailEvalOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R))
      T₁.atlas (E i))
    (L₂ : ∀ i, TailEvalOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R))
      T₂.atlas (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {H₁ H₂ : RateThreshold m} {K₁ K₂ : ℝ}
    (tr₁ : ∀ q : RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
        t.sign t.band.castSucc t.prefixValues,
      TailTransitionOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R))
        T₁.atlas A E L₁ (productFactorTransitionRequest T₁ T₂ true t q.val) H₁ K₁)
    (tr₂ : ∀ q : RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
        t.sign t.band.castSucc t.prefixValues,
      TailTransitionOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R))
        T₂.atlas A E L₂ (productFactorTransitionRequest T₁ T₂ false t q.val) H₂ K₂)
    {i : ι} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (d₁ : ∀ q, ProductFactorLocalData (tr₁ q) i z hz)
    (d₂ : ∀ q, ProductFactorLocalData (tr₂ q) i z hz)
    (region : Set (ComplexSpace (n + k)))
    (hregion : ∀ q, region ⊆ (d₁ q).region ∩ (d₂ q).region)
    (c : ℝ)
    (hc : c ∈ (sourcePrefixTruncation (rawProductTree T₁.atlas.tree T₂.atlas.tree)
      t.sign t.band t.prefixValues t.budget).terms) :
    {r : RawProductRepresentative T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
      t.sign (nextLevel t.band) (Fin.snoc t.prefixValues c) // region ⊆ r.domain} := by
  classical
  let ChildIndex := RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
    t.sign (nextLevel t.band) (Fin.snoc t.prefixValues c)
  let ParentIndex := RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
    t.sign t.band.castSucc t.prefixValues
  let parent : ChildIndex → ParentIndex := fun u =>
    ⟨(Fin.init u.val.1, Fin.init u.val.2),
      (productTransition_factor_coverage T₁ T₂ (t := t) c hc u).1⟩
  let leftExponent : ChildIndex → ℝ := fun u => u.val.1 (Fin.last t.band.val)
  let rightExponent : ChildIndex → ℝ := fun u => u.val.2 (Fin.last t.band.val)
  have hleftTerms : ∀ u : ChildIndex,
      leftExponent u ∈ (tr₁ (parent u)).truncation.terms := by
    intro u
    apply product_factor_transition_contains_source_child T₁ T₂ true ht
      (parent u).property (tr₁ (parent u))
    · exact (productTransition_factor_coverage T₁ T₂ (t := t) c hc u).2.1
    · exact (productTransition_factor_coverage T₁ T₂ (t := t) c hc u).2.2.1
  have hrightTerms : ∀ u : ChildIndex,
      rightExponent u ∈ (tr₂ (parent u)).truncation.terms := by
    intro u
    apply product_factor_transition_contains_source_child T₁ T₂ false ht
      (parent u).property (tr₂ (parent u))
    · exact (productTransition_factor_coverage T₁ T₂ (t := t) c hc u).2.2.2.1
    · exact (productTransition_factor_coverage T₁ T₂ (t := t) c hc u).2.2.2.2
  let leftTerm (u : ChildIndex) : (tr₁ (parent u)).truncation.terms :=
    ⟨leftExponent u, hleftTerms u⟩
  let rightTerm (u : ChildIndex) : (tr₂ (parent u)).truncation.terms :=
    ⟨rightExponent u, hrightTerms u⟩
  have hleftLabel (u : ChildIndex) :
      PacketLabel.child t.band (parent u).val.1 (leftExponent u) =
        ⟨nextLevel t.band, u.val.1⟩ := by
    apply Sigma.ext
    · apply Fin.ext
      rfl
    · have hs : Fin.snoc (Fin.init u.val.1) (leftExponent u) = u.val.1 := by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp [Fin.snoc_last, leftExponent]
        · intro j
          rw [Fin.snoc_castSucc]
          change u.val.1 j.castSucc = u.val.1 j.castSucc
          rfl
      exact heq_of_eq hs
  have hrightLabel (u : ChildIndex) :
      PacketLabel.child t.band (parent u).val.2 (rightExponent u) =
        ⟨nextLevel t.band, u.val.2⟩ := by
    apply Sigma.ext
    · apply Fin.ext
      rfl
    · have hs : Fin.snoc (Fin.init u.val.2) (rightExponent u) = u.val.2 := by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp [Fin.snoc_last, rightExponent]
        · intro j
          rw [Fin.snoc_castSucc]
          change u.val.2 j.castSucc = u.val.2 j.castSucc
          rfl
      exact heq_of_eq hs
  let r : RawProductRepresentative T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
      t.sign (nextLevel t.band) (Fin.snoc t.prefixValues c) := {
    lift := productChildLift (E i) t.sign t.band
    left := fun u =>
      (congrArg (T₁.atlas.coefficientFamily.raw t.sign) (hleftLabel u)) ▸
        (d₁ (parent u)).child (leftTerm u)
    right := fun u =>
      (congrArg (T₂.atlas.coefficientFamily.raw t.sign) (hrightLabel u)) ▸
        (d₂ (parent u)).child (rightTerm u)
    left_lift := by
      intro u
      have hEq := congrArg (T₁.atlas.coefficientFamily.raw t.sign) (hleftLabel u)
      have htag := (d₁ (parent u)).child_data (leftTerm u)
      calc
        _ = (T₁.atlas.coefficientFamily.raw t.sign
            (PacketLabel.child t.band (parent u).val.1 (leftExponent u))).tag
              ((d₁ (parent u)).child (leftTerm u)) :=
          product_liftedFunction_tag_cast hEq ((d₁ (parent u)).child (leftTerm u))
        _ = _ := htag.2.trans
          (tailEvalOn_child_lift (L₁ i) t.sign t.band (parent u).val.1 (leftExponent u))
    right_lift := by
      intro u
      have hEq := congrArg (T₂.atlas.coefficientFamily.raw t.sign) (hrightLabel u)
      have htag := (d₂ (parent u)).child_data (rightTerm u)
      calc
        _ = (T₂.atlas.coefficientFamily.raw t.sign
            (PacketLabel.child t.band (parent u).val.2 (rightExponent u))).tag
              ((d₂ (parent u)).child (rightTerm u)) :=
          product_liftedFunction_tag_cast hEq ((d₂ (parent u)).child (rightTerm u))
        _ = _ := htag.2.trans
          (tailEvalOn_child_lift (L₂ i) t.sign t.band (parent u).val.2 (rightExponent u)) }
  refine ⟨r, ?_⟩
  intro x hx
  apply (r.mem_domain x).mpr
  intro u
  have hregion' := hregion (parent u) hx
  have hleftDomain := (d₁ (parent u)).child_data (leftTerm u) |>.1 hregion'.1
  have hrightDomain := (d₂ (parent u)).child_data (rightTerm u) |>.1 hregion'.2
  have hEqLeft := congrArg (T₁.atlas.coefficientFamily.raw t.sign) (hleftLabel u)
  have hEqRight := congrArg (T₂.atlas.coefficientFamily.raw t.sign) (hrightLabel u)
  have hleftDomain' : x ∈
      (T₁.atlas.coefficientFamily.raw t.sign ⟨nextLevel t.band, u.val.1⟩).domain (r.left u) := by
    change x ∈ (T₁.atlas.coefficientFamily.raw t.sign ⟨nextLevel t.band, u.val.1⟩).domain
      (hEqLeft ▸ (d₁ (parent u)).child (leftTerm u))
    rw [product_liftedFunction_domain_cast hEqLeft
      ((d₁ (parent u)).child (leftTerm u))]
    exact hleftDomain
  have hrightDomain' : x ∈
      (T₂.atlas.coefficientFamily.raw t.sign ⟨nextLevel t.band, u.val.2⟩).domain (r.right u) := by
    change x ∈ (T₂.atlas.coefficientFamily.raw t.sign ⟨nextLevel t.band, u.val.2⟩).domain
      (hEqRight ▸ (d₂ (parent u)).child (rightTerm u))
    rw [product_liftedFunction_domain_cast hEqRight
      ((d₂ (parent u)).child (rightTerm u))]
    exact hrightDomain
  exact ⟨hleftDomain', hrightDomain'⟩

private theorem product_transition_parent_rep_nonempty
    {R W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)
    (L₁ : ∀ i, TailEvalOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R))
      T₁.atlas (E i))
    (L₂ : ∀ i, TailEvalOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R))
      T₂.atlas (E i))
    {t : TransitionRequest m} {H₁ H₂ : RateThreshold m} {K₁ K₂ : ℝ}
    (tr₁ : ∀ q : RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
        t.sign t.band.castSucc t.prefixValues,
      TailTransitionOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R))
        T₁.atlas A E L₁ (productFactorTransitionRequest T₁ T₂ true t q.val) H₁ K₁)
    (tr₂ : ∀ q : RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
        t.sign t.band.castSucc t.prefixValues,
      TailTransitionOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R))
        T₂.atlas A E L₂ (productFactorTransitionRequest T₁ T₂ false t q.val) H₂ K₂)
    {i : ι} {z : ℂ} (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (d₁ : ∀ q, ProductFactorLocalData (tr₁ q) i z hz)
    (d₂ : ∀ q, ProductFactorLocalData (tr₂ q) i z hz)
    (region : Set (ComplexSpace (n + k)))
    (hregion : ∀ q, region ⊆ (d₁ q).region ∩ (d₂ q).region) :
    Nonempty {parent : ((productAtlas hN₁ hN₂).raw t.sign
      ⟨t.band.castSucc, t.prefixValues⟩).Representative //
      region ⊆ ((productAtlas hN₁ hN₂).raw t.sign
        ⟨t.band.castSucc, t.prefixValues⟩).domain parent ∧
        ((productAtlas hN₁ hN₂).raw t.sign
          ⟨t.band.castSucc, t.prefixValues⟩).tag parent = (E i).lift t.sign t.band} := by
  classical
  let ParentIndex := RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
    t.sign t.band.castSucc t.prefixValues
  by_cases hroot : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m) =
      ⟨p.castSucc, π + π'⟩
  · obtain ⟨hfst, hsnd⟩ := Sigma.ext_iff.mp hroot
    have hband : p = t.band := (Fin.castSucc_inj.mp hfst).symm
    subst p
    have hprefix : t.prefixValues = π + π' := eq_of_heq hsnd
    have hleftReach := product_normal_reachable_prefix hN₁ t.sign
    have hrightReach := product_normal_reachable_prefix hN₂ t.sign
    have hrawFiber : (π, π') ∈ rawPrefixProductFiber T₁.atlas.tree T₂.atlas.tree
        t.sign (Nat.le_of_lt t.band.isLt) (π + π') :=
      ⟨hleftReach, hrightReach, rfl⟩
    have hrootFiber' : (π, π') ∈ prodFiber T₁.atlas T₂.atlas t.sign
        t.band.castSucc (π + π') := by
      simpa [prodFiber, rawProductFiberFinset, PacketAtlas.coefficientFamily] using
        (finite_rawPrefixProductFiber T₁.atlas.tree T₂.atlas.tree t.sign
          (Nat.le_of_lt t.band.isLt) (π + π')).mem_toFinset.mpr hrawFiber
    have hrootFiber : (π, π') ∈ prodFiber T₁.atlas T₂.atlas t.sign
        t.band.castSucc t.prefixValues := by
      simpa [hprefix] using hrootFiber'
    let qroot : ParentIndex := ⟨(π, π'), hrootFiber⟩
    let F₁ := T₁.atlas.raw t.sign ⟨t.band.castSucc, π⟩
    let F₂ := T₂.atlas.raw t.sign ⟨t.band.castSucc, π'⟩
    have hrawRoot : (productAtlas hN₁ hN₂).raw t.sign
        ⟨t.band.castSucc, t.prefixValues⟩ = liftedMul F₁ F₂ := by
      simpa [hprefix] using (productAtlas_spec hN₁ hN₂).2.1 t.sign
    let addRep : AddRep F₁ F₂ := {
      lift := (E i).lift t.sign t.band
      repF := (d₁ qroot).parent
      repG := (d₂ qroot).parent
      coherentF := by simpa [F₁, qroot, productFactorTransitionRequest] using (d₁ qroot).parent_tag
      coherentG := by simpa [F₂, qroot, productFactorTransitionRequest] using (d₂ qroot).parent_tag }
    let parent : ((productAtlas hN₁ hN₂).raw t.sign
        ⟨t.band.castSucc, t.prefixValues⟩).Representative := hrawRoot.symm ▸ addRep
    have hAddDomain : region ⊆ (liftedMul F₁ F₂).domain addRep := by
      intro x hx
      change x ∈ F₁.domain addRep.repF ∧ x ∈ F₂.domain addRep.repG
      exact ⟨(d₁ qroot).parent_domain ((hregion qroot hx).1),
        (d₂ qroot).parent_domain ((hregion qroot hx).2)⟩
    have hParentDomain : region ⊆
        ((productAtlas hN₁ hN₂).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).domain parent := by
      intro x hx
      rw [product_liftedFunction_domain_cast hrawRoot.symm addRep]
      exact hAddDomain hx
    have hParentTag :
        ((productAtlas hN₁ hN₂).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).tag parent =
          (E i).lift t.sign t.band := by
      rw [product_liftedFunction_tag_cast hrawRoot.symm addRep]
      rfl
    exact ⟨⟨parent, ⟨hParentDomain, hParentTag⟩⟩⟩
  · have hrawOther := (productAtlas_spec hN₁ hN₂).2.2 t.sign t.band.castSucc
      t.prefixValues hroot
    let r : RawProductRepresentative T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
        t.sign t.band.castSucc t.prefixValues := {
      lift := (E i).lift t.sign t.band
      left := fun q => (d₁ q).parent
      right := fun q => (d₂ q).parent
      left_lift := fun q => (d₁ q).parent_tag
      right_lift := fun q => (d₂ q).parent_tag }
    let parent : ((productAtlas hN₁ hN₂).raw t.sign
        ⟨t.band.castSucc, t.prefixValues⟩).Representative := hrawOther.symm ▸ r
    have hRdomain : region ⊆ r.domain := by
      intro x hx
      apply (r.mem_domain x).mpr
      intro q
      exact ⟨(d₁ q).parent_domain ((hregion q hx).1),
        (d₂ q).parent_domain ((hregion q hx).2)⟩
    have hParentDomain : region ⊆
        ((productAtlas hN₁ hN₂).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).domain parent := by
      intro x hx
      rw [product_liftedFunction_domain_cast hrawOther.symm r]
      exact hRdomain hx
    have hParentTag :
        ((productAtlas hN₁ hN₂).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).tag parent =
          (E i).lift t.sign t.band := by
      rw [product_liftedFunction_tag_cast hrawOther.symm r]
      rfl
    exact ⟨⟨parent, ⟨hParentDomain, hParentTag⟩⟩⟩

set_option maxHeartbeats 4000000 in
private theorem product_transition_local_witness_nonempty
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p (π + π') R)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L₁ : ∀ i, TailEvalOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R))
      T₁.atlas (E i))
    (L₂ : ∀ i, TailEvalOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R))
      T₂.atlas (E i))
    (Lp : ∀ i, TailEvalOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) (E i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    (τ : PrefixTruncation (productAtlas hN₁ hN₂).tree t.sign t.band t.prefixValues t.budget)
    (hτ : τ = sourcePrefixTruncation (productAtlas hN₁ hN₂).tree
      t.sign t.band t.prefixValues t.budget)
    (hTree : (productAtlas hN₁ hN₂).tree = rawProductTree T₁.atlas.tree T₂.atlas.tree)
    {H₁ H₂ : RateThreshold m} {K₁ K₂ : ℝ}
    (tr₁ : ∀ q : RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
        t.sign t.band.castSucc t.prefixValues,
      TailTransitionOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R))
        T₁.atlas A E L₁ (productFactorTransitionRequest T₁ T₂ true t q.val) H₁ K₁)
    (tr₂ : ∀ q : RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
        t.sign t.band.castSucc t.prefixValues,
      TailTransitionOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R))
        T₂.atlas A E L₂ (productFactorTransitionRequest T₁ T₂ false t q.val) H₂ K₂)
    {i : ι} {z : ℂ} (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hfloor : (A.test i).workingAnchor - R.backstep < z.re)
    (hr₁ : H₁.Ready (A.test i).path z.re)
    (hr₂ : H₂.Ready (A.test i).path z.re) :
    Nonempty (ProductTransitionLocalWitness (L := Lp) t τ i z hz) := by
  classical
  let Index := RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
    t.sign t.band.castSucc t.prefixValues
  let d₁ : ∀ q : Index, ProductFactorLocalData (tr₁ q) i z hz := fun q =>
    productFactorLocalData (tr₁ q) i z hz ⟨hfloor, hr₁⟩
  let d₂ : ∀ q : Index, ProductFactorLocalData (tr₂ q) i z hz := fun q =>
    productFactorLocalData (tr₂ q) i z hz ⟨hfloor, hr₂⟩
  let regionFactors : Set (ComplexSpace (n + k)) :=
    ⋂ q : Index, (d₁ q).region ∩ (d₂ q).region
  have hregionFactorsOpen : IsOpen regionFactors :=
    isOpen_iInter_of_finite fun q => (d₁ q).region_open.inter (d₂ q).region_open
  have hinputFactors : (A.test i).input z ∈ regionFactors := by
    rw [Set.mem_iInter]
    intro q
    exact ⟨(d₁ q).input_mem, (d₂ q).input_mem⟩
  obtain ⟨Urate, room, hUrateOpen, hUrate, hroomLift, hroomCover⟩ :=
    Hilbert16.PacketCalculus.bandMonomial_local_coverage (E i) t.sign t.band
      (0 : Space m) z hz.1
  let region := regionFactors ∩ room.domain
  have hregionOpen : IsOpen region := hregionFactorsOpen.inter room.domain_open
  have hinputRegion : (A.test i).input z ∈ region :=
    ⟨hinputFactors, hroomCover z ⟨hUrate, hz.1⟩⟩
  have hregionFactor : ∀ q, region ⊆ (d₁ q).region ∩ (d₂ q).region := by
    intro q x hx
    exact (Set.mem_iInter.mp hx.1 q)
  let parentData := Classical.choice <|
    product_transition_parent_rep_nonempty T₁ T₂ hN₁ hN₂ L₁ L₂ tr₁ tr₂ hz
      d₁ d₂ region hregionFactor
  have hchildNe : ∀ c : ℝ, PacketLabel.child t.band t.prefixValues c ≠
      (⟨p.castSucc, π + π'⟩ : PacketLabel m) := by
    intro c hEq
    have hlevel := congrArg (fun lab : PacketLabel m => lab.1.val) hEq
    simp only [PacketLabel.child, Fin.val_mk, Fin.val_castSucc] at hlevel
    have hband := (hR.2 t ht).1
    omega
  let child : ∀ a : τ.terms,
      ((productAtlas hN₁ hN₂).raw t.sign
        (PacketLabel.child t.band t.prefixValues a.val)).Representative := fun a => by
    have hcRaw : a.val ∈
        (sourcePrefixTruncation (rawProductTree T₁.atlas.tree T₂.atlas.tree)
          t.sign t.band t.prefixValues t.budget).terms := by
      have hterms : τ.terms =
          (sourcePrefixTruncation (rawProductTree T₁.atlas.tree T₂.atlas.tree)
            t.sign t.band t.prefixValues t.budget).terms := by
        rw [hτ, hTree]
      let av : ℝ := a.val
      have hmem : av ∈ τ.terms := by simpa [av] using a.property
      rw [hterms] at hmem
      simpa [av] using hmem
    let rChild := product_factor_child_raw_rep T₁ T₂ L₁ L₂ ht tr₁ tr₂ hz d₁ d₂
      region hregionFactor a.val hcRaw
    have hrawChild := (productAtlas_spec hN₁ hN₂).2.2 t.sign
      (nextLevel t.band) (Fin.snoc t.prefixValues a.val) (hchildNe a.val)
    exact hrawChild.symm ▸ rChild.val
  have hchildData : ∀ a : τ.terms,
      region ⊆ ((productAtlas hN₁ hN₂).raw t.sign
        (PacketLabel.child t.band t.prefixValues a.val)).domain (child a) ∧
      ((productAtlas hN₁ hN₂).raw t.sign
        (PacketLabel.child t.band t.prefixValues a.val)).tag (child a) =
          ((Lp i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift := by
    intro a
    have hcRaw : a.val ∈
        (sourcePrefixTruncation (rawProductTree T₁.atlas.tree T₂.atlas.tree)
          t.sign t.band t.prefixValues t.budget).terms := by
      have hterms : τ.terms =
          (sourcePrefixTruncation (rawProductTree T₁.atlas.tree T₂.atlas.tree)
            t.sign t.band t.prefixValues t.budget).terms := by
        rw [hτ, hTree]
      let av : ℝ := a.val
      have hmem : av ∈ τ.terms := by simpa [av] using a.property
      rw [hterms] at hmem
      simpa [av] using hmem
    let rChild := product_factor_child_raw_rep T₁ T₂ L₁ L₂ ht tr₁ tr₂ hz d₁ d₂
      region hregionFactor a.val hcRaw
    have hrawChild := (productAtlas_spec hN₁ hN₂).2.2 t.sign
      (nextLevel t.band) (Fin.snoc t.prefixValues a.val) (hchildNe a.val)
    have hdom : region ⊆ (liftedRawProduct T₁.atlas.coefficientFamily
        T₂.atlas.coefficientFamily t.sign (nextLevel t.band)
        (Fin.snoc t.prefixValues a.val)).domain rChild.val := rChild.property
    have htag : (liftedRawProduct T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
        t.sign (nextLevel t.band) (Fin.snoc t.prefixValues a.val)).tag rChild.val =
          ((Lp i).raw t.sign (PacketLabel.child t.band t.prefixValues a.val)).lift := by
      change rChild.val.lift = _
      exact (tailEvalOn_child_lift (Lp i) t.sign t.band t.prefixValues a.val).symm
    refine ⟨?_, ?_⟩
    · intro x hx
      change x ∈ ((productAtlas hN₁ hN₂).raw t.sign
        ⟨nextLevel t.band, Fin.snoc t.prefixValues a.val⟩).domain
          (hrawChild.symm ▸ rChild.val)
      rw [product_liftedFunction_domain_cast hrawChild.symm rChild.val]
      exact hdom hx
    · calc
        _ = (liftedRawProduct T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
            t.sign (nextLevel t.band) (Fin.snoc t.prefixValues a.val)).tag rChild.val :=
              product_liftedFunction_tag_cast hrawChild.symm rChild.val
        _ = _ := htag
  refine ⟨{
    region := region
    parent := parentData.1
    child := child
    rate := room.logarithm t.band
    region_open := hregionOpen
    input_mem := hinputRegion
    parent_domain := parentData.2.1
    parent_tag := parentData.2.2
    child_data := hchildData
    rate_domain := by
      intro x hx
      exact ((CurrentRoom.mem_domain room x).mp hx.2).1 t.band
    rate_tag := (room.logarithm_lift t.band).trans hroomLift }⟩

private theorem product_transition_parent_representative_jet
    {R W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L₁ : ∀ i, TailEvalOn
      (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas (E i))
    (L₂ : ∀ i, TailEvalOn
      (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas (E i))
    (Lp : ∀ i, TailEvalOn (tailRequested p (π + π') R)
      (productAtlas hN₁ hN₂) (E i))
    (hEval : ∀ i, ProductEvalSpec hN₁ hN₂ (L₁ i) (L₂ i) (Lp i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {i : ι} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (cover₁ : FactorReadsAt (L₁ i) z) (cover₂ : FactorReadsAt (L₂ i) z)
    (w : ProductTransitionLocalWitness (L := Lp) t
      (sourcePrefixTruncation (productAtlas hN₁ hN₂).tree
        t.sign t.band t.prefixValues t.budget) i z hz)
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word
        (((productAtlas hN₁ hN₂).raw t.sign
          ⟨t.band.castSucc, t.prefixValues⟩).value w.parent)
        ((A.test i).input z) =
      ∑ q : RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
          t.sign t.band.castSucc t.prefixValues,
        ((wordSplits word).map fun qp =>
          ((L₁ i).raw t.sign ⟨t.band.castSucc, q.val.1⟩).jet qp.1 z *
            ((L₂ i).raw t.sign ⟨t.band.castSucc, q.val.2⟩).jet qp.2 z).sum := by
  classical
  let parentLabel : PacketLabel m := ⟨t.band.castSucc, t.prefixValues⟩
  by_cases hroot : parentLabel = (⟨p.castSucc, π + π'⟩ : PacketLabel m)
  · obtain ⟨hfst, hsnd⟩ := Sigma.ext_iff.mp hroot
    have hband : p = t.band := (Fin.castSucc_inj.mp hfst).symm
    subst p
    have hprefix : t.prefixValues = π + π' := eq_of_heq hsnd
    have hrawLabel :
        (productAtlas hN₁ hN₂).raw t.sign parentLabel =
          (productAtlas hN₁ hN₂).raw t.sign ⟨t.band.castSucc, π + π'⟩ := by
      simpa [parentLabel, hprefix]
    let parentRoot := product_liftedFunction_rep_cast hrawLabel w.parent
    have hparentDomRoot : (A.test i).input z ∈
        ((productAtlas hN₁ hN₂).raw t.sign ⟨t.band.castSucc, π + π'⟩).domain parentRoot := by
      rw [product_liftedFunction_rep_cast_domain hrawLabel w.parent]
      exact w.parent_domain w.input_mem
    have hparentTagRoot :
        ((productAtlas hN₁ hN₂).raw t.sign ⟨t.band.castSucc, π + π'⟩).tag parentRoot =
          (E i).lift t.sign t.band := by
      calc
        _ = ((productAtlas hN₁ hN₂).raw t.sign parentLabel).tag w.parent :=
          product_liftedFunction_rep_cast_tag hrawLabel w.parent
        _ = (E i).lift t.sign t.band := by
          simpa [parentLabel, hprefix] using w.parent_tag
    have hmul := (productAtlas_spec hN₁ hN₂).2.1 t.sign
    let r := product_liftedFunction_rep_cast hmul parentRoot
    have hr : r.lift = (E i).lift t.sign t.band :=
      (product_liftedFunction_rep_cast_tag hmul parentRoot).trans hparentTagRoot
    have hrDom : (A.test i).input z ∈
        (liftedMul (T₁.atlas.raw t.sign ⟨t.band.castSucc, π⟩)
          (T₂.atlas.raw t.sign ⟨t.band.castSucc, π'⟩)).domain r := by
      rw [product_liftedFunction_rep_cast_domain hmul parentRoot]
      exact hparentDomRoot
    have hz₁ := cover₁ t.sign ⟨t.band.castSucc, π⟩
      (Or.inl ⟨t.band, π, rfl, tailRequested_root t.band π _ t.sign,
        BandRoom.fringe_subset_belowSide _ hz⟩)
    have hz₂ := cover₂ t.sign ⟨t.band.castSucc, π'⟩
      (Or.inl ⟨t.band, π', rfl, tailRequested_root t.band π' _ t.sign,
        BandRoom.fringe_subset_belowSide _ hz⟩)
    have hrootJet := product_liftedMulRepresentative_jet
      ((L₁ i).raw t.sign ⟨t.band.castSucc, π⟩) ((L₂ i).raw t.sign ⟨t.band.castSucc, π'⟩)
      ((E i).lift t.sign t.band) ((L₁ i).lift t.sign t.band π) ((L₂ i).lift t.sign t.band π')
      r hr hz₁ hz₂ hrDom word
    have hrootValue := funext (product_liftedFunction_rep_cast_value hmul parentRoot)
    have hparentValue :
        ((productAtlas hN₁ hN₂).raw t.sign parentLabel).value w.parent =
          ((productAtlas hN₁ hN₂).raw t.sign ⟨t.band.castSucc, π + π'⟩).value parentRoot := by
      funext y
      exact (product_liftedFunction_rep_cast_value hrawLabel w.parent y).symm
    calc
      _ = complexIndependentJet word
          (((productAtlas hN₁ hN₂).raw t.sign ⟨t.band.castSucc, π + π'⟩).value parentRoot)
          ((A.test i).input z) := by
            exact congrArg (fun f => complexIndependentJet word f ((A.test i).input z)) hparentValue
      _ = ∑ q : RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
            t.sign t.band.castSucc (π + π'),
          ((wordSplits word).map fun qp =>
            ((L₁ i).raw t.sign ⟨t.band.castSucc, q.val.1⟩).jet qp.1 z *
              ((L₂ i).raw t.sign ⟨t.band.castSucc, q.val.2⟩).jet qp.2 z).sum := by
                rw [← hrootValue, product_root_fiber_sum T₁ T₂ hN₁ hN₂ L₁ L₂ t.sign word i z]
                exact hrootJet
      _ = _ := by rw [hprefix]
  · have hrawOther := (productAtlas_spec hN₁ hN₂).2.2 t.sign
      t.band.castSucc t.prefixValues hroot
    let r : RawProductRepresentative T₁.atlas.coefficientFamily
        T₂.atlas.coefficientFamily t.sign t.band.castSucc t.prefixValues :=
      product_liftedFunction_rep_cast hrawOther w.parent
    have hdomRep : r.domain =
        ((productAtlas hN₁ hN₂).raw t.sign parentLabel).domain w.parent := by
      change (liftedRawProduct T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
        t.sign t.band.castSucc t.prefixValues).domain r = _
      exact product_liftedFunction_rep_cast_domain hrawOther w.parent
    have hx : (A.test i).input z ∈ r.domain := by
      rw [hdomRep]
      exact w.parent_domain w.input_mem
    have htagRep :
        (liftedRawProduct T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
          t.sign t.band.castSucc t.prefixValues).tag r =
        ((productAtlas hN₁ hN₂).raw t.sign parentLabel).tag w.parent := by
      simpa [r] using (product_liftedFunction_rep_cast_tag hrawOther w.parent)
    have hrlift : r.lift = (E i).lift t.sign t.band := by
      change (liftedRawProduct T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
        t.sign t.band.castSucc t.prefixValues).tag r = _
      exact htagRep.trans w.parent_tag
    let leftEval (q : RawProductIndex T₁.atlas.coefficientFamily
        T₂.atlas.coefficientFamily t.sign t.band.castSucc t.prefixValues) :=
      productEvaluation_restrictPoint ((L₁ i).raw t.sign ⟨t.band.castSucc, q.val.1⟩)
        z (cover₁ _ _ (productFactorTransitionParent_demand T₁ T₂ true ht q.property hz))
    let rightEval (q : RawProductIndex T₁.atlas.coefficientFamily
        T₂.atlas.coefficientFamily t.sign t.band.castSucc t.prefixValues) :=
      productEvaluation_restrictPoint ((L₂ i).raw t.sign ⟨t.band.castSucc, q.val.2⟩)
        z (cover₂ _ _ (productFactorTransitionParent_demand T₁ T₂ false ht q.property hz))
    have hleftLift : ∀ q, (leftEval q).lift = (E i).lift t.sign t.band := by
      intro q
      exact (L₁ i).lift t.sign t.band q.val.1
    have hrightLift : ∀ q, (rightEval q).lift = (E i).lift t.sign t.band := by
      intro q
      exact (L₂ i).lift t.sign t.band q.val.2
    have hparentJet := product_rawProductRepresentative_jet t.sign t.band.castSucc
      t.prefixValues leftEval rightEval ((E i).lift t.sign t.band)
      hleftLift hrightLift r hrlift (z := z) (Set.mem_singleton _) (Set.mem_singleton _)
      hx word
    have hvalue :
        ((productAtlas hN₁ hN₂).raw t.sign parentLabel).value w.parent =
          (liftedRawProduct T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
            t.sign t.band.castSucc t.prefixValues).value r := by
      funext y
      exact (product_liftedFunction_rep_cast_value hrawOther w.parent y).symm
    rw [hvalue]
    exact hparentJet

private theorem product_transition_child_representative_jet
    {R W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L₁ : ∀ i, TailEvalOn
      (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas (E i))
    (L₂ : ∀ i, TailEvalOn
      (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas (E i))
    (Lp : ∀ i, TailEvalOn (tailRequested p (π + π') R)
      (productAtlas hN₁ hN₂) (E i))
    (hEval : ∀ i, ProductEvalSpec hN₁ hN₂ (L₁ i) (L₂ i) (Lp i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {τ : PrefixTruncation (productAtlas hN₁ hN₂).tree
      t.sign t.band t.prefixValues t.budget}
    (hτ : τ = sourcePrefixTruncation (productAtlas hN₁ hN₂).tree
      t.sign t.band t.prefixValues t.budget)
    (hTree : (productAtlas hN₁ hN₂).tree =
      rawProductTree T₁.atlas.tree T₂.atlas.tree)
    {i : ι} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (cover₁ : FactorReadsAt (L₁ i) z) (cover₂ : FactorReadsAt (L₂ i) z)
    (w : ProductTransitionLocalWitness (L := Lp) t τ i z hz)
    {H₁ H₂ : RateThreshold m} {K₁ K₂ : ℝ}
    (tr₁ : ∀ q : RawProductIndex T₁.atlas.coefficientFamily
        T₂.atlas.coefficientFamily t.sign t.band.castSucc t.prefixValues,
      TailTransitionOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R))
        T₁.atlas A E L₁ (productFactorTransitionRequest T₁ T₂ true t q.val) H₁ K₁)
    (tr₂ : ∀ q : RawProductIndex T₁.atlas.coefficientFamily
        T₂.atlas.coefficientFamily t.sign t.band.castSucc t.prefixValues,
      TailTransitionOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R))
        T₂.atlas A E L₂ (productFactorTransitionRequest T₁ T₂ false t q.val) H₂ K₂)
    (hchildNe : ∀ c : ℝ, PacketLabel.child t.band t.prefixValues c ≠
      (⟨p.castSucc, π + π'⟩ : PacketLabel m))
    (a : τ.terms) (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word
        (((productAtlas hN₁ hN₂).raw t.sign
          (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a))
        ((A.test i).input z) =
      ∑ u : RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
          t.sign (nextLevel t.band) (Fin.snoc t.prefixValues a.val),
        ((wordSplits word).map fun qp =>
          ((L₁ i).raw t.sign ⟨nextLevel t.band, u.val.1⟩).jet qp.1 z *
            ((L₂ i).raw t.sign ⟨nextLevel t.band, u.val.2⟩).jet qp.2 z).sum := by
  classical
  let childLabel := PacketLabel.child t.band t.prefixValues a.val
  have hlabelOut : childLabel = ⟨nextLevel t.band, Fin.snoc t.prefixValues a.val⟩ := by
    apply Sigma.ext
    · apply Fin.ext
      simp [childLabel, PacketLabel.child, nextLevel]
    · simp [childLabel, PacketLabel.child, nextLevel]
  have hne : (⟨nextLevel t.band, Fin.snoc t.prefixValues a.val⟩ : PacketLabel m) ≠
      ⟨p.castSucc, π + π'⟩ := by
    intro heq
    apply hchildNe a.val
    exact hlabelOut.trans heq
  have hraw := (productAtlas_spec hN₁ hN₂).2.2 t.sign
    (nextLevel t.band) (Fin.snoc t.prefixValues a.val) hne
  have hrawLabel : (productAtlas hN₁ hN₂).raw t.sign childLabel =
      liftedRawProduct T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
        t.sign (nextLevel t.band) (Fin.snoc t.prefixValues a.val) := by
    rw [hlabelOut]
    exact hraw
  let r : RawProductRepresentative T₁.atlas.coefficientFamily
      T₂.atlas.coefficientFamily t.sign (nextLevel t.band)
      (Fin.snoc t.prefixValues a.val) :=
    product_liftedFunction_rep_cast hrawLabel (w.child a)
  have hx : (A.test i).input z ∈ r.domain := by
    change (A.test i).input z ∈
      (liftedRawProduct T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
        t.sign (nextLevel t.band) (Fin.snoc t.prefixValues a.val)).domain r
    rw [product_liftedFunction_rep_cast_domain hrawLabel (w.child a)]
    exact (w.child_data a).1 w.input_mem
  let commonLift := productChildLift (E i) t.sign t.band
  have hrLift : r.lift = commonLift := by
    calc
      _ = ((liftedRawProduct T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
        t.sign (nextLevel t.band) (Fin.snoc t.prefixValues a.val)).tag r) := by rfl
      _ = ((productAtlas hN₁ hN₂).raw t.sign childLabel).tag (w.child a) := by
        simpa [r] using product_liftedFunction_rep_cast_tag hrawLabel (w.child a)
      _ = ((Lp i).raw t.sign childLabel).lift := (w.child_data a).2
      _ = commonLift := by
        simpa [commonLift] using
          (tailEvalOn_child_lift (Lp i) t.sign t.band t.prefixValues a.val)
  have hterms : τ.terms =
      (sourcePrefixTruncation (rawProductTree T₁.atlas.tree T₂.atlas.tree)
        t.sign t.band t.prefixValues t.budget).terms := by
    rw [hτ, hTree]
  have haRaw : a.val ∈
      (sourcePrefixTruncation (rawProductTree T₁.atlas.tree T₂.atlas.tree)
        t.sign t.band t.prefixValues t.budget).terms := by
    let av : ℝ := a.val
    have hmem : av ∈ τ.terms := by simpa [av] using a.property
    have hmem' := hterms ▸ hmem
    simpa [av] using hmem'
  let ChildIndex := RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
    t.sign (nextLevel t.band) (Fin.snoc t.prefixValues a.val)
  let ParentIndex := RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
    t.sign t.band.castSucc t.prefixValues
  let coverage : ∀ u : ChildIndex,
      (Fin.init u.val.1, Fin.init u.val.2) ∈
          prodFiber T₁.atlas T₂.atlas t.sign t.band.castSucc t.prefixValues ∧
        u.val.1 (Fin.last t.band.val) ∈ factorSourceChildren T₁.atlas T₂.atlas true t
          (Fin.init u.val.1, Fin.init u.val.2) ∧
        u.val.1 (Fin.last t.band.val) < factorBudget T₁.atlas T₂.atlas true t
          (Fin.init u.val.1, Fin.init u.val.2) ∧
        u.val.2 (Fin.last t.band.val) ∈ factorSourceChildren T₁.atlas T₂.atlas false t
          (Fin.init u.val.1, Fin.init u.val.2) ∧
        u.val.2 (Fin.last t.band.val) < factorBudget T₁.atlas T₂.atlas false t
          (Fin.init u.val.1, Fin.init u.val.2) := fun u =>
      productTransition_factor_coverage T₁ T₂ a.val haRaw u
  let parent (u : ChildIndex) : ParentIndex :=
    ⟨(Fin.init u.val.1, Fin.init u.val.2), (coverage u).1⟩
  let leftExponent (u : ChildIndex) : ℝ := u.val.1 (Fin.last t.band.val)
  let rightExponent (u : ChildIndex) : ℝ := u.val.2 (Fin.last t.band.val)
  have hleftTerms : ∀ u : ChildIndex,
      leftExponent u ∈ (tr₁ (parent u)).truncation.terms := by
    intro u
    exact product_factor_transition_contains_source_child T₁ T₂ true ht
      (parent u).property (tr₁ (parent u)) (coverage u).2.1 (coverage u).2.2.1
  have hrightTerms : ∀ u : ChildIndex,
      rightExponent u ∈ (tr₂ (parent u)).truncation.terms := by
    intro u
    exact product_factor_transition_contains_source_child T₁ T₂ false ht
      (parent u).property (tr₂ (parent u)) (coverage u).2.2.2.1
      (coverage u).2.2.2.2
  have hleftDomain (u : ChildIndex) :
      z ∈ (L₁ i).domain t.sign
        (PacketLabel.child t.band (parent u).val.1 (leftExponent u)) :=
    (productFactorTransitionChild_domain T₁ T₂ true L₁ ht (parent u).property
      (tr₁ (parent u)) (hleftTerms u) hz cover₁).2
  have hrightDomain (u : ChildIndex) :
      z ∈ (L₂ i).domain t.sign
        (PacketLabel.child t.band (parent u).val.2 (rightExponent u)) :=
    (productFactorTransitionChild_domain T₁ T₂ false L₂ ht (parent u).property
      (tr₂ (parent u)) (hrightTerms u) hz cover₂).2
  have hleftLabel (u : ChildIndex) :
      PacketLabel.child t.band (parent u).val.1 (leftExponent u) =
        ⟨nextLevel t.band, u.val.1⟩ := by
    apply Sigma.ext
    · apply Fin.ext
      simp [PacketLabel.child, nextLevel]
    · simp [PacketLabel.child, nextLevel, parent, leftExponent, Fin.snoc_init_self]
  have hrightLabel (u : ChildIndex) :
      PacketLabel.child t.band (parent u).val.2 (rightExponent u) =
        ⟨nextLevel t.band, u.val.2⟩ := by
    apply Sigma.ext
    · apply Fin.ext
      simp [PacketLabel.child, nextLevel]
    · simp [PacketLabel.child, nextLevel, parent, rightExponent, Fin.snoc_init_self]
  let A₁ := T₁.atlas.coefficientFamily
  let A₂ := T₂.atlas.coefficientFamily
  let leftRawLabel (u : ChildIndex) :=
    congrArg (T₁.atlas.raw t.sign) (hleftLabel u)
  let rightRawLabel (u : ChildIndex) :=
    congrArg (T₂.atlas.raw t.sign) (hrightLabel u)
  let D : Set ℂ := ({z} : Set ℂ)
  let leftEval (u : ChildIndex) :
      LiftedEvaluation (T₁.atlas.raw t.sign ⟨nextLevel t.band, u.val.1⟩) D
        (A.test i).input :=
    (leftRawLabel u) ▸ productEvaluation_restrictPoint
      ((L₁ i).raw t.sign (PacketLabel.child t.band (parent u).val.1 (leftExponent u)))
      z (hleftDomain u)
  let rightEval (u : ChildIndex) :
      LiftedEvaluation (T₂.atlas.raw t.sign ⟨nextLevel t.band, u.val.2⟩) D
        (A.test i).input :=
    (rightRawLabel u) ▸ productEvaluation_restrictPoint
      ((L₂ i).raw t.sign (PacketLabel.child t.band (parent u).val.2 (rightExponent u)))
      z (hrightDomain u)
  let commonLift := productChildLift (E i) t.sign t.band
  have hleftLift : ∀ u, (leftEval u).lift = commonLift := by
    intro u
    dsimp [leftEval]
    calc
      _ = (productEvaluation_restrictPoint
          ((L₁ i).raw t.sign
            (PacketLabel.child t.band (parent u).val.1 (leftExponent u)))
          z (hleftDomain u)).lift :=
            product_liftedEvaluation_lift_cast (leftRawLabel u) _
      _ = commonLift := by
        simpa [commonLift, productEvaluation_restrictPoint] using
          (tailEvalOn_child_lift (L₁ i) t.sign t.band (parent u).val.1 (leftExponent u))
  have hrightLift : ∀ u, (rightEval u).lift = commonLift := by
    intro u
    dsimp [rightEval]
    calc
      _ = (productEvaluation_restrictPoint
          ((L₂ i).raw t.sign
            (PacketLabel.child t.band (parent u).val.2 (rightExponent u)))
          z (hrightDomain u)).lift :=
            product_liftedEvaluation_lift_cast (rightRawLabel u) _
      _ = commonLift := by
        simpa [commonLift, productEvaluation_restrictPoint] using
          (tailEvalOn_child_lift (L₂ i) t.sign t.band (parent u).val.2 (rightExponent u))
  have hleftJet (u : ChildIndex) (v : List (ComplexDerivativeSlot (n + k))) :
      (leftEval u).jet v z =
        ((L₁ i).raw t.sign ⟨nextLevel t.band, u.val.1⟩).jet v z := by
    dsimp [leftEval]
    have hjetCast := product_liftedEvaluation_jet_cast (leftRawLabel u)
      (productEvaluation_restrictPoint
        ((L₁ i).raw t.sign
          (PacketLabel.child t.band (parent u).val.1 (leftExponent u)))
        z (hleftDomain u))
    have h := congrFun (congrFun hjetCast v) z
    calc
      (leftEval u).jet v z =
          ((L₁ i).raw t.sign
            (PacketLabel.child t.band (parent u).val.1 (leftExponent u))).jet v z := by
        dsimp [leftEval]
        exact h
      _ = ((L₁ i).raw t.sign ⟨nextLevel t.band, u.val.1⟩).jet v z := by
        rw [hleftLabel u]
  have hrightJet (u : ChildIndex) (v : List (ComplexDerivativeSlot (n + k))) :
      (rightEval u).jet v z =
        ((L₂ i).raw t.sign ⟨nextLevel t.band, u.val.2⟩).jet v z := by
    dsimp [rightEval]
    have hjetCast := product_liftedEvaluation_jet_cast (rightRawLabel u)
      (productEvaluation_restrictPoint
        ((L₂ i).raw t.sign
          (PacketLabel.child t.band (parent u).val.2 (rightExponent u)))
        z (hrightDomain u))
    have h := congrFun (congrFun hjetCast v) z
    calc
      (rightEval u).jet v z =
          ((L₂ i).raw t.sign
            (PacketLabel.child t.band (parent u).val.2 (rightExponent u))).jet v z := by
        dsimp [rightEval]
        exact h
      _ = ((L₂ i).raw t.sign ⟨nextLevel t.band, u.val.2⟩).jet v z := by
        rw [hrightLabel u]
  have hrlift : r.lift = commonLift := by
    calc
      _ = ((liftedRawProduct T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
        t.sign (nextLevel t.band) (Fin.snoc t.prefixValues a.val)).tag r) := by rfl
      _ = ((productAtlas hN₁ hN₂).raw t.sign childLabel).tag (w.child a) := by
        simpa [r] using product_liftedFunction_rep_cast_tag hrawLabel (w.child a)
      _ = ((Lp i).raw t.sign childLabel).lift := (w.child_data a).2
      _ = commonLift := by
        simpa [commonLift] using
          (tailEvalOn_child_lift (Lp i) t.sign t.band t.prefixValues a.val)
  have hjet := product_rawProductRepresentative_jet t.sign (nextLevel t.band)
    (Fin.snoc t.prefixValues a.val) leftEval rightEval commonLift
    hleftLift hrightLift r hrlift (by simp [D]) (by simp [D]) hx word
  have hvalue :
      ((productAtlas hN₁ hN₂).raw t.sign childLabel).value (w.child a) =
        (liftedRawProduct T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
          t.sign (nextLevel t.band) (Fin.snoc t.prefixValues a.val)).value r := by
    funext y
    exact (product_liftedFunction_rep_cast_value hrawLabel (w.child a) y).symm
  rw [hvalue]
  simpa only [liftedRawProduct, hleftJet, hrightJet] using hjet

private theorem product_transition_output_remainder_jet
    {R W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L₁ : ∀ i, TailEvalOn
      (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas (E i))
    (L₂ : ∀ i, TailEvalOn
      (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas (E i))
    (Lp : ∀ i, TailEvalOn (tailRequested p (π + π') R)
      (productAtlas hN₁ hN₂) (E i))
    (hEval : ∀ i, ProductEvalSpec hN₁ hN₂ (L₁ i) (L₂ i) (Lp i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {i : ι} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (cover₁ : FactorReadsAt (L₁ i) z) (cover₂ : FactorReadsAt (L₂ i) z)
    (w : ProductTransitionLocalWitness (L := Lp) t
      (sourcePrefixTruncation (productAtlas hN₁ hN₂).tree
        t.sign t.band t.prefixValues t.budget) i z hz)
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word (fun x =>
      ((productAtlas hN₁ hN₂).raw t.sign
        ⟨t.band.castSucc, t.prefixValues⟩).value w.parent x -
      ∑ a : (sourcePrefixTruncation (productAtlas hN₁ hN₂).tree
          t.sign t.band t.prefixValues t.budget).terms,
        Complex.exp (-(a.val : ℂ) * Complex.exp
          ((C.logarithm t.sign t.band t.band).value w.rate x)) *
          ((productAtlas hN₁ hN₂).raw t.sign
            (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a) x)
      ((A.test i).input z) =
      (∑ q : RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
          t.sign t.band.castSucc t.prefixValues,
        ((wordSplits word).map fun qp =>
          ((L₁ i).raw t.sign ⟨t.band.castSucc, q.val.1⟩).jet qp.1 z *
            ((L₂ i).raw t.sign ⟨t.band.castSucc, q.val.2⟩).jet qp.2 z).sum) -
      ∑ a : (sourcePrefixTruncation (productAtlas hN₁ hN₂).tree
          t.sign t.band t.prefixValues t.budget).terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
            complexIndependentJet qp.2
              (((productAtlas hN₁ hN₂).raw t.sign
                (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a))
              ((A.test i).input z)).sum := by
  classical
  let τ := sourcePrefixTruncation (productAtlas hN₁ hN₂).tree
    t.sign t.band t.prefixValues t.budget
  let U := w.region
  let x := (A.test i).input z
  let parentFn := ((productAtlas hN₁ hN₂).raw t.sign
    ⟨t.band.castSucc, t.prefixValues⟩).value w.parent
  let phaseFn (a : ℝ) : ComplexSpace (n + k) → ℂ := fun y =>
    Complex.exp (-(a : ℂ) * Complex.exp
      ((C.logarithm t.sign t.band t.band).value w.rate y))
  let termFn (a : ℝ) : ComplexSpace (n + k) → ℂ := fun y =>
    if ha : a ∈ τ.terms then
      phaseFn a y * ((productAtlas hN₁ hN₂).raw t.sign
        (PacketLabel.child t.band t.prefixValues a)).value (w.child ⟨a, ha⟩) y
    else 0
  have hparentSmooth : ContDiffOn ℝ (⊤ : ℕ∞) parentFn U :=
    (((productAtlas hN₁ hN₂).raw t.sign
      ⟨t.band.castSucc, t.prefixValues⟩).smooth w.parent).mono w.parent_domain
  have hparentDiff : ∀ u y, y ∈ U →
      DifferentiableAt ℝ (complexIndependentJet u parentFn) y := by
    intro u y hy
    exact Hilbert16.PacketCalculus.smooth_jets_differentiable
      parentFn U w.region_open hparentSmooth u y hy
  have htermSmooth : ∀ a, ∀ ha : a ∈ τ.terms,
      ContDiffOn ℝ (⊤ : ℕ∞) (termFn a) U := by
    intro a ha
    let childFn := ((productAtlas hN₁ hN₂).raw t.sign
      (PacketLabel.child t.band t.prefixValues a)).value (w.child ⟨a, ha⟩)
    have hrateSmooth := ((C.logarithm t.sign t.band t.band).smooth w.rate).mono
      w.rate_domain
    have hphase : ContDiffOn ℝ (⊤ : ℕ∞) (phaseFn a) U := by
      dsimp [phaseFn]
      exact (contDiffOn_const.mul hrateSmooth.cexp).cexp
    have hchild : ContDiffOn ℝ (⊤ : ℕ∞) childFn U := by
      dsimp [childFn]
      exact (((productAtlas hN₁ hN₂).raw t.sign
        (PacketLabel.child t.band t.prefixValues a)).smooth (w.child ⟨a, ha⟩)).mono
        (w.child_data ⟨a, ha⟩).1
    simpa [termFn, phaseFn, childFn, ha] using hphase.mul hchild
  have htermDiff : ∀ a, ∀ ha : a ∈ τ.terms, ∀ u y, y ∈ U →
      DifferentiableAt ℝ (complexIndependentJet u (termFn a)) y := by
    intro a ha u y hy
    exact Hilbert16.PacketCalculus.smooth_jets_differentiable (termFn a) U
      w.region_open (htermSmooth a ha) u y hy
  have htermSum : ∀ y,
      (∑ a : τ.terms,
        Complex.exp (-(a.val : ℂ) * Complex.exp
          ((C.logarithm t.sign t.band t.band).value w.rate y)) *
          ((productAtlas hN₁ hN₂).raw t.sign
            (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a) y) =
        ∑ a ∈ τ.terms, termFn a y := by
    intro y
    rw [Finset.univ_eq_attach]
    rw [← Finset.sum_attach (s := τ.terms)]
    apply Finset.sum_congr rfl
    intro a ha
    simp [termFn, phaseFn, ha]
  have hparentJet := product_transition_parent_representative_jet
    T₁ T₂ hN₁ hN₂ L₁ L₂ Lp hEval ht hz cover₁ cover₂ w word
  have htermJet : ∀ a : τ.terms,
      complexIndependentJet word (termFn a.val) x =
        ((wordSplits word).map fun qp =>
          transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
            complexIndependentJet qp.2
              (((productAtlas hN₁ hN₂).raw t.sign
                (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a)) x).sum := by
    intro a
    let childFn := ((productAtlas hN₁ hN₂).raw t.sign
      (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a)
    have hrateSmooth := ((C.logarithm t.sign t.band t.band).smooth w.rate).mono
      w.rate_domain
    have hphaseSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (phaseFn a.val) U := by
      dsimp [phaseFn]
      exact (contDiffOn_const.mul hrateSmooth.cexp).cexp
    have hchildSmooth : ContDiffOn ℝ (⊤ : ℕ∞) childFn U := by
      dsimp [childFn]
      exact (((productAtlas hN₁ hN₂).raw t.sign
        (PacketLabel.child t.band t.prefixValues a.val)).smooth (w.child a)).mono
        (w.child_data a).1
    have hphaseDiff : ∀ u y, y ∈ U →
        DifferentiableAt ℝ (complexIndependentJet u (phaseFn a.val)) y := by
      intro u y hy
      exact Hilbert16.PacketCalculus.smooth_jets_differentiable (phaseFn a.val) U
        w.region_open hphaseSmooth u y hy
    have hchildDiff : ∀ u y, y ∈ U →
        DifferentiableAt ℝ (complexIndependentJet u childFn) y := by
      intro u y hy
      exact Hilbert16.PacketCalculus.smooth_jets_differentiable childFn U
        w.region_open hchildSmooth u y hy
    have hmul := Hilbert16.PacketCalculus.complexIndependentJet_mul_all_explicit
      word (phaseFn a.val) childFn U w.region_open hphaseDiff hchildDiff x w.input_mem
    have hweightEq (u : List (ComplexDerivativeSlot (n + k))) :
        transitionWeightJet (E i) t.sign t.band a.val u z =
          complexIndependentJet u (phaseFn a.val) x :=
      product_transitionWeightJet_eq_rateRepresentative t.sign t.band a.val z hz.1
        w.rate (w.rate_domain w.input_mem) w.rate_tag u
    calc
      complexIndependentJet word (termFn a.val) x =
          complexIndependentJet word (fun y => phaseFn a.val y * childFn y) x := by
        congr 1
        funext y
        simp [termFn, phaseFn, childFn, a.property]
      _ = ((wordSplits word).map fun qp =>
            complexIndependentJet qp.1 (phaseFn a.val) x *
              complexIndependentJet qp.2 childFn x).sum := hmul
      _ = _ := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro qp _
        rw [(hweightEq qp.1).symm]
  have hjetExpand := Hilbert16.PacketCalculus.remainder_jet_expand
    parentFn τ.terms termFn word U w.region_open hparentDiff
    (fun a ha u y hy => htermDiff a ha u y hy)
  calc
    complexIndependentJet word (fun y => parentFn y -
        ∑ a : τ.terms,
          Complex.exp (-(a.val : ℂ) * Complex.exp
            ((C.logarithm t.sign t.band t.band).value w.rate y)) *
            ((productAtlas hN₁ hN₂).raw t.sign
              (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a) y) x
        = complexIndependentJet word
            (fun y => parentFn y - ∑ a ∈ τ.terms, termFn a y) x := by
              congr 1
              funext y
              rw [htermSum]
    _ = complexIndependentJet word parentFn x -
        ∑ a ∈ τ.terms, complexIndependentJet word (termFn a) x :=
          hjetExpand x w.input_mem
    _ = (∑ q : RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
          t.sign t.band.castSucc t.prefixValues,
        ((wordSplits word).map fun qp =>
          ((L₁ i).raw t.sign ⟨t.band.castSucc, q.val.1⟩).jet qp.1 z *
            ((L₂ i).raw t.sign ⟨t.band.castSucc, q.val.2⟩).jet qp.2 z).sum) -
        ∑ a : τ.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
              complexIndependentJet qp.2
                (((productAtlas hN₁ hN₂).raw t.sign
                  (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a)) x).sum := by
              rw [hparentJet]
              congr 1
              rw [← Finset.sum_attach (s := τ.terms)]
              apply Finset.sum_congr rfl
              intro a ha
              exact htermJet a

private theorem productFactorTransitionChild_uniform_bound
    {R : PacketRequest m n k b} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E}
    (left : Bool)
    (L : ∀ i, TailEvalOn (tailRequested p (if left then π else π')
      (factorRequest T₁.atlas T₂.atlas left R))
      (if left then T₁.atlas else T₂.atlas) (E i))
    (η G Mleaf : ℝ)
    (Hlater : RateThreshold m)
    (hLater : ∀ i sign (j : Fin m) (hj : j.val + 1 < m) (α : Space j.val) (a : ℝ)
      (huse : (⟨sign, PacketLabel.child j α a, none, j, .fringe⟩ : PacketDomainUse m) ∈
        (factorRequest T₁.atlas T₂.atlas left R).domainUses)
      (word : List (ComplexDerivativeSlot (n + k))),
      word ∈ (factorRequest T₁.atlas T₂.atlas left R).derivatives →
      ∀ z, z ∈ ((A.test i).geometry.room sign j).fringe →
      B.toUniformPacketBounds.threshold.Ready (A.test i).path z.re →
      ((A.test i).workingAnchor - R.backstep < z.re ∧ Hlater.Ready (A.test i).path z.re) →
      ‖((L i).raw sign (PacketLabel.child j α a)).jet word z‖ ≤
        Real.exp (η * (((A.test i).geometry.determination sign j).scale j z).re + G))
    (hη : 0 < η) (hG : 0 ≤ G) (hMleaf : 0 ≤ Mleaf)
    (hTerminal : ∀ sign ν,
      (sign, PacketLabel.leaf m ν) ∈
        factorCutLabels T₁.atlas T₂.atlas left p (if left then π else π') R →
      ∀ word ∈ W.derivatives, ∀ i z,
        z ∈ (L i).domain sign (PacketLabel.leaf m ν) →
        (∃ j, z ∈ ((A.test i).geometry.room sign j).domain) →
        logPlusNorm (((L i).raw sign (PacketLabel.leaf m ν)).jet word z) ≤ Mleaf)
    (hwordRefine : ∀ word,
      word ∈ (factorRequest T₁.atlas T₂.atlas left R).derivatives → word ∈ W.derivatives)
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {q : Space t.band.val × Space t.band.val}
    (hq : q ∈ prodFiber T₁.atlas T₂.atlas t.sign t.band.castSucc t.prefixValues)
    {Htr : RateThreshold m} {Ktr : ℝ}
    (tr : TailTransitionOn (tailRequested p (if left then π else π')
      (factorRequest T₁.atlas T₂.atlas left R))
      (if left then T₁.atlas else T₂.atlas) A E L
      (productFactorTransitionRequest T₁ T₂ left t q) Htr Ktr)
    {a : ℝ} (ha : a ∈ tr.truncation.terms) :
    ∀ (word : List (ComplexDerivativeSlot (n + k))),
      word ∈ (factorRequest T₁.atlas T₂.atlas left R).derivatives →
      ∀ i z, z ∈ ((A.test i).geometry.room t.sign t.band).fringe →
      FactorReadsAt (L i) z →
      B.toUniformPacketBounds.threshold.Ready (A.test i).path z.re →
      ((A.test i).workingAnchor - R.backstep < z.re ∧ Hlater.Ready (A.test i).path z.re) →
      ‖((L i).raw t.sign (PacketLabel.child t.band (if left then q.1 else q.2) a)).jet word z‖ ≤
        Real.exp (η * (((A.test i).geometry.determination t.sign t.band).scale t.band z).re +
          max G Mleaf) := by
  intro word hword i z hz covered hB hH
  have hdata := productFactorTransitionChild_domain T₁ T₂ left L ht hq tr ha hz covered
  have hscale : 0 ≤
      (((A.test i).geometry.determination t.sign t.band).scale t.band z).re :=
    ((A.test i).geometry.scale_re_positive le_rfl hz.1).le
  by_cases hlast : t.band.val + 1 = m
  · let childLabel := PacketLabel.child t.band (if left then q.1 else q.2) a
    let ν := castLeaf childLabel hlast
    have hleaf : childLabel = PacketLabel.leaf m ν :=
      Hilbert16.PacketCalculus.packetLabel_eq_leaf' childLabel hlast
    have hlabelLeaf : (t.sign, PacketLabel.leaf m ν) ∈
        factorCutLabels T₁.atlas T₂.atlas left p (if left then π else π') R := by
      rw [← hleaf]
      exact productFactorTransitionChild_cut_mem T₁ T₂ left ht hq hdata.1
    have hdomLeaf : z ∈ (L i).domain t.sign (PacketLabel.leaf m ν) := hleaf ▸ hdata.2
    have hleafBound := hTerminal t.sign ν hlabelLeaf word (hwordRefine word hword)
      i z hdomLeaf ⟨t.band, hz.1⟩
    have hleafBound' : logPlusNorm (((L i).raw t.sign childLabel).jet word z) ≤ Mleaf := by
      rw [hleaf]
      exact hleafBound
    calc
      ‖((L i).raw t.sign childLabel).jet word z‖ ≤
          Real.exp (logPlusNorm (((L i).raw t.sign childLabel).jet word z)) :=
        product_norm_le_exp_logPlusNorm _
      _ ≤ Real.exp Mleaf := Real.exp_le_exp.mpr hleafBound'
      _ ≤ Real.exp (η * (((A.test i).geometry.determination t.sign t.band).scale t.band z).re +
          max G Mleaf) := by
        apply Real.exp_le_exp.mpr
        have hGmax : Mleaf ≤ max G Mleaf := le_max_right _ _
        nlinarith [mul_nonneg hη.le hscale]
  · have hj : t.band.val + 1 < m := by omega
    have huse : (⟨t.sign, PacketLabel.child t.band (if left then q.1 else q.2) a,
        none, t.band, .fringe⟩ : PacketDomainUse m) ∈
        (factorRequest T₁.atlas T₂.atlas left R).domainUses := by
      exact productFactorTransitionChildUse_mem T₁ T₂ left ht hq hdata.1
    have hLaterBound := hLater i t.sign t.band hj (if left then q.1 else q.2) a
      huse word hword z hz hB hH
    have hGmax : G ≤ max G Mleaf := le_max_left _ _
    exact hLaterBound.trans (Real.exp_le_exp.mpr
      (add_le_add_right hGmax (η *
        (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)))

private theorem product_weighted_child_jet_norm_le
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {C' : PacketCore Tag F n b} (E : PacketEvaluation C' T)
    (sign : Bool) (j : Fin m) (c : ℝ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (childJet : List (ComplexDerivativeSlot (n + k)) → ℂ)
    {η Kw Kc budget : ℝ} (hKw : 0 ≤ Kw) (hKc : 0 ≤ Kc)
    (hscale : 0 ≤ ((T.geometry.determination sign j).scale j z).re)
    (hmargin : budget + 2 * η ≤ c)
    (hweight : ∀ qp ∈ wordSplits word,
      ‖transitionWeightJet E sign j c qp.1 z‖ ≤ Kw * Real.exp (-(c - η) *
        ((T.geometry.determination sign j).scale j z).re))
    (hchild : ∀ qp ∈ wordSplits word,
      ‖childJet qp.2‖ ≤ Kc * Real.exp (η *
        ((T.geometry.determination sign j).scale j z).re)) :
    ‖((wordSplits word).map fun qp =>
      transitionWeightJet E sign j c qp.1 z * childJet qp.2).sum‖ ≤
      ((2 : ℝ) ^ word.length * Kw * Kc) * Real.exp (-budget *
        ((T.geometry.determination sign j).scale j z).re) := by
  let S := ((T.geometry.determination sign j).scale j z).re
  have hterm : ∀ qp ∈ wordSplits word,
      ‖transitionWeightJet E sign j c qp.1 z * childJet qp.2‖ ≤
        Kw * Kc * Real.exp (-budget * S) := by
    intro qp hqp
    rw [norm_mul]
    calc
      _ ≤ (Kw * Real.exp (-(c - η) * S)) * (Kc * Real.exp (η * S)) :=
        mul_le_mul (hweight qp hqp) (hchild qp hqp) (norm_nonneg _)
          (mul_nonneg hKw (Real.exp_nonneg _))
      _ = Kw * Kc * Real.exp ((-c + 2 * η) * S) := by
        rw [mul_mul_mul_comm, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Kw * Kc * Real.exp (-budget * S) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (by linarith) hscale))
          (mul_nonneg hKw hKc)
  refine (norm_list_sum_le_map _ _).trans ?_
  have h := list_sum_le_length_mul
    ((wordSplits word).map fun qp =>
      ‖transitionWeightJet E sign j c qp.1 z * childJet qp.2‖)
    (Kw * Kc * Real.exp (-budget * S)) (by
      intro x hx
      obtain ⟨qp, hqp, rfl⟩ := List.mem_map.mp hx
      exact hterm qp hqp)
  simpa only [List.length_map, wordSplits_card, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    using h

private theorem product_factor_transition_parent_norm_bound
    {R : PacketRequest m n k b} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (left : Bool)
    {L : ∀ i, TailEvalOn (tailRequested p (if left then π else π')
      (factorRequest T₁.atlas T₂.atlas left R))
      (if left then T₁.atlas else T₂.atlas) (E i)}
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {q : Space t.band.val × Space t.band.val}
    (hq : q ∈ prodFiber T₁.atlas T₂.atlas t.sign t.band.castSucc t.prefixValues)
    {Htr : RateThreshold m} {Ktr : ℝ}
    (tr : TailTransitionOn (tailRequested p (if left then π else π')
      (factorRequest T₁.atlas T₂.atlas left R))
      (if left then T₁.atlas else T₂.atlas) A E L
      (productFactorTransitionRequest T₁ T₂ left t q) Htr Ktr)
    (η G Bweight D : ℝ)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hword : word ∈ (factorRequest T₁.atlas T₂.atlas left R).derivatives)
    {i : ι} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (covered : FactorReadsAt (L i) z)
    (hfloor : (A.test i).workingAnchor - R.backstep < z.re)
    (hChild : ∀ (a : tr.truncation.terms) (u : List (ComplexDerivativeSlot (n + k))),
      u.Sublist word →
      ‖((L i).raw t.sign
        (PacketLabel.child t.band (if left then q.1 else q.2) a.val)).jet u z‖ ≤
        Real.exp (η * (((A.test i).geometry.determination t.sign t.band).scale
          t.band z).re + G))
    (hWeight : ∀ c (u : List (ComplexDerivativeSlot (n + k))), u.Sublist word →
      ‖transitionWeightJet (E i) t.sign t.band c u z‖ ≤
        Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band u c Bweight D *
          Real.exp (-(c - η) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re))
    (hReady : Htr.Ready (A.test i).path z.re) :
    let lower := childLowerBound (if left then T₁.atlas.tree else T₂.atlas.tree)
      t.sign t.band (if left then q.1 else q.2)
    let Ksum := ∑ a : tr.truncation.terms,
      (2 : ℝ) ^ word.length *
        ((wordSplits word).map fun qp =>
          Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a.val Bweight D).sum *
        Real.exp G
    ‖((L i).raw t.sign ⟨t.band.castSucc, if left then q.1 else q.2⟩).jet word z‖ ≤
      (Ktr + Ksum) * Real.exp (max 0 (2 * η - lower) *
        (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  dsimp only
  let lower := childLowerBound (if left then T₁.atlas.tree else T₂.atlas.tree)
    t.sign t.band (if left then q.1 else q.2)
  let S := (((A.test i).geometry.determination t.sign t.band).scale t.band z).re
  let Ksum := ∑ a : tr.truncation.terms,
    (2 : ℝ) ^ word.length *
      ((wordSplits word).map fun qp =>
        Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a.val Bweight D).sum * Real.exp G
  have hS : 0 ≤ S := ((A.test i).geometry.scale_re_positive le_rfl hz.1).le
  have hweightSumNonneg (a : tr.truncation.terms) :
      0 ≤ ((wordSplits word).map fun qp =>
        Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a.val Bweight D).sum := by
    apply List.sum_nonneg
    intro c hc
    obtain ⟨qp, hqp, rfl⟩ := List.mem_map.mp hc
    exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg _ _ _ _ _ _
  have hKsum : 0 ≤ Ksum := by
    change 0 ≤ ∑ a : tr.truncation.terms,
      (2 : ℝ) ^ word.length *
        ((wordSplits word).map fun qp =>
          Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1
            a.val Bweight D).sum * Real.exp G
    apply Finset.sum_nonneg
    intro a ha
    exact mul_nonneg
      (mul_nonneg (by positivity) (hweightSumNonneg a)) (Real.exp_nonneg _)
  have hParentExpansion := product_factor_transition_parent_expansion T₁ T₂ left L
    ht hq tr word hword hz covered hfloor hReady
  have hRem : ‖tr.remainder i word z‖ ≤ Ktr * Real.exp
      (-(factorBudget T₁.atlas T₂.atlas left t q) * S) := by
    simpa [productFactorTransitionRequest, S] using tr.estimate i word
      (by simpa [tailRequested] using hword) z ⟨
        (A.test i).mem_ownerRegion_onTail (L i).room t.sign t.band .fringe hfloor hz,
        hfloor.le, hReady⟩
  have hKtr : 0 ≤ Ktr := by
    have hnonneg := norm_nonneg (tr.remainder i word z)
    have hexp : 0 < Real.exp
        (-(factorBudget T₁.atlas T₂.atlas left t q) * S) := Real.exp_pos _
    nlinarith [hRem]
  have hfactorBudget : 0 ≤ factorBudget T₁.atlas T₂.atlas left t q := by
    unfold factorBudget
    have hmin : min 0 (if left then childLowerBound T₂.atlas.tree t.sign t.band q.2
        else childLowerBound T₁.atlas.tree t.sign t.band q.1) ≤ 0 := min_le_left _ _
    linarith [le_max_left 0 t.budget]
  have hremExp : Real.exp
      (-(factorBudget T₁.atlas T₂.atlas left t q) * S) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonneg hfactorBudget hS]
  have hremBound : ‖tr.remainder i word z‖ ≤ Ktr := by
    calc
      _ ≤ Ktr * Real.exp (-(factorBudget T₁.atlas T₂.atlas left t q) * S) := hRem
      _ ≤ Ktr * 1 := mul_le_mul_of_nonneg_left hremExp hKtr
      _ = Ktr := by ring
  have htermBound : ∀ a : tr.truncation.terms,
      ‖((wordSplits word).map fun qp =>
        transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
          ((L i).raw t.sign (PacketLabel.child t.band
            (if left then q.1 else q.2) a.val)).jet qp.2 z).sum‖ ≤
        ((2 : ℝ) ^ word.length *
          ((wordSplits word).map fun qp =>
            Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a.val Bweight D).sum * Real.exp G) *
          Real.exp (-(lower - 2 * η) * S) := by
    intro a
    let facList := (wordSplits word).map fun qp =>
      Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a.val Bweight D
    have hweight' : ∀ qp ∈ wordSplits word,
        ‖transitionWeightJet (E i) t.sign t.band a.val qp.1 z‖ ≤
          facList.sum * Real.exp (-(a.val - η) * S) := by
      intro qp hqp
      have hfacmem : Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a.val Bweight D ∈ facList :=
        List.mem_map.mpr ⟨qp, hqp, rfl⟩
      have hfac : Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a.val Bweight D ≤ facList.sum :=
        List.single_le_sum
          (fun x hx => by
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
            exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg _ _ _ _ _ _) _ hfacmem
      exact (hWeight a.val qp.1
        (Hilbert16.PacketCalculus.wordSplits_sublist word qp hqp).1).trans
        (mul_le_mul_of_nonneg_right hfac (Real.exp_nonneg _))
    have hchild' : ∀ qp ∈ wordSplits word,
        ‖((L i).raw t.sign (PacketLabel.child t.band
          (if left then q.1 else q.2) a.val)).jet qp.2 z‖ ≤
          Real.exp G * Real.exp (η * S) := by
      intro qp hqp
      calc
        _ ≤ Real.exp (η * S + G) :=
          hChild a qp.2 (Hilbert16.PacketCalculus.wordSplits_sublist word qp hqp).2
        _ = Real.exp G * Real.exp (η * S) := by
          rw [← Real.exp_add]
          congr 1
          ring
    have hsource : a.val ∈ factorSourceChildren T₁.atlas T₂.atlas left t q :=
      (productFactorTransitionChild_domain T₁ T₂ left L ht hq tr a.property hz covered).1
    have hsourceTerms : a.val ∈
        (sourcePrefixTruncation (if left then T₁.atlas.tree else T₂.atlas.tree)
          t.sign t.band (if left then q.1 else q.2)
          (factorBudget T₁.atlas T₂.atlas left t q)).terms := by
      simpa [factorSourceChildren] using hsource
    have hsourceExact := ((sourcePrefixTruncation
      (if left then T₁.atlas.tree else T₂.atlas.tree) t.sign t.band
      (if left then q.1 else q.2) (factorBudget T₁.atlas T₂.atlas left t q)).exact_terms
        a.val).mp hsourceTerms
    have hlower : lower ≤ a.val := by
      cases left with
      | false =>
          have hl := childLowerBound_le T₂.atlas.tree t.sign t.band q.2 hsourceExact.1
          simpa [lower] using hl
      | true =>
          have hl := childLowerBound_le T₁.atlas.tree t.sign t.band q.1 hsourceExact.1
          simpa [lower] using hl
    have hmargin : lower - 2 * η + 2 * η ≤ a.val := by linarith
    have hweighted := product_weighted_child_jet_norm_le (E i) t.sign t.band a.val
      word z (fun u => ((L i).raw t.sign
        (PacketLabel.child t.band (if left then q.1 else q.2) a.val)).jet u z)
      (List.sum_nonneg fun c hc => by
        obtain ⟨qp, _, rfl⟩ := List.mem_map.mp hc
        exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg _ _ _ _ _ _)
      (Real.exp_nonneg _) hS hmargin hweight' hchild'
    simpa [facList, S, mul_assoc, mul_left_comm, mul_comm] using hweighted
  have hsumNorm : ‖∑ a : tr.truncation.terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
            ((L i).raw t.sign (PacketLabel.child t.band
              (if left then q.1 else q.2) a.val)).jet qp.2 z).sum‖ ≤
      Ksum * Real.exp (-(lower - 2 * η) * S) := by
    calc
      _ ≤ ∑ a : tr.truncation.terms,
          ‖((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
              ((L i).raw t.sign (PacketLabel.child t.band
                (if left then q.1 else q.2) a.val)).jet qp.2 z).sum‖ := norm_sum_le _ _
      _ ≤ ∑ a : tr.truncation.terms,
          ((2 : ℝ) ^ word.length *
            ((wordSplits word).map fun qp =>
              Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a.val Bweight D).sum * Real.exp G) *
            Real.exp (-(lower - 2 * η) * S) :=
          Finset.sum_le_sum fun a _ => htermBound a
      _ = Ksum * Real.exp (-(lower - 2 * η) * S) := by
          simp only [Ksum]
          rw [← Finset.sum_mul]
  have hC : 0 ≤ max 0 (2 * η - lower) := le_max_left _ _
  have hC' : 2 * η - lower ≤ max 0 (2 * η - lower) := le_max_right _ _
  have hExp : Real.exp (-(lower - 2 * η) * S) ≤
      Real.exp (max 0 (2 * η - lower) * S) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hS (sub_nonneg.mpr hC')]
  have hExpOne : 1 ≤ Real.exp (max 0 (2 * η - lower) * S) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hC hS)
  calc
    _ = ‖tr.remainder i word z +
        ∑ a : tr.truncation.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
              ((L i).raw t.sign (PacketLabel.child t.band
                (if left then q.1 else q.2) a.val)).jet qp.2 z).sum‖ := by
          rw [← hParentExpansion]
    _ ≤ ‖tr.remainder i word z‖ + ‖∑ a : tr.truncation.terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
              ((L i).raw t.sign (PacketLabel.child t.band
                (if left then q.1 else q.2) a.val)).jet qp.2 z).sum‖ := norm_add_le _ _
    _ ≤ Ktr + Ksum * Real.exp (-(lower - 2 * η) * S) := add_le_add hremBound hsumNorm
    _ ≤ Ktr * Real.exp (max 0 (2 * η - lower) * S) +
        Ksum * Real.exp (max 0 (2 * η - lower) * S) := by
          apply add_le_add
          · simpa only [mul_one] using mul_le_mul_of_nonneg_left hExpOne hKtr
          · exact mul_le_mul_of_nonneg_left hExp hKsum
    _ = (Ktr + Ksum) * Real.exp (max 0 (2 * η - lower) * S) := by ring

private theorem product_factor_transition_parent_norm_bound_subwords
    {R : PacketRequest m n k b} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (left : Bool)
    {L : ∀ i, TailEvalOn (tailRequested p (if left then π else π')
      (factorRequest T₁.atlas T₂.atlas left R))
      (if left then T₁.atlas else T₂.atlas) (E i)}
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {q : Space t.band.val × Space t.band.val}
    (hq : q ∈ prodFiber T₁.atlas T₂.atlas t.sign t.band.castSucc t.prefixValues)
    {Htr : RateThreshold m} {Ktr : ℝ}
    (hKtr : 0 ≤ Ktr)
    (tr : TailTransitionOn (tailRequested p (if left then π else π')
      (factorRequest T₁.atlas T₂.atlas left R))
      (if left then T₁.atlas else T₂.atlas) A E L
      (productFactorTransitionRequest T₁ T₂ left t q) Htr Ktr)
    (η G Bweight D : ℝ) (word : List (ComplexDerivativeSlot (n + k)))
    (hword : word ∈ (factorRequest T₁.atlas T₂.atlas left R).derivatives)
    {i : ι} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (covered : FactorReadsAt (L i) z)
    (hfloor : (A.test i).workingAnchor - R.backstep < z.re)
    (hChild : ∀ (a : tr.truncation.terms) (u : List (ComplexDerivativeSlot (n + k))),
      u.Sublist word →
      ‖((L i).raw t.sign
        (PacketLabel.child t.band (if left then q.1 else q.2) a.val)).jet u z‖ ≤
        Real.exp (η * (((A.test i).geometry.determination t.sign t.band).scale
          t.band z).re + G))
    (hWeight : ∀ c (u : List (ComplexDerivativeSlot (n + k))), u.Sublist word →
      ‖transitionWeightJet (E i) t.sign t.band c u z‖ ≤
        Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band u c Bweight D *
          Real.exp (-(c - η) *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re))
    (hReady : Htr.Ready (A.test i).path z.re) :
    let lower := childLowerBound (if left then T₁.atlas.tree else T₂.atlas.tree)
      t.sign t.band (if left then q.1 else q.2)
    let rate := max 0 (2 * η - lower)
    let Uwords := word.sublists.toFinset
    let localK (u : List (ComplexDerivativeSlot (n + k))) :=
      Ktr + ∑ a : tr.truncation.terms,
        (2 : ℝ) ^ u.length *
          ((wordSplits u).map fun qp =>
            Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1
              a.val Bweight D).sum * Real.exp G
    let K := ∑ u ∈ Uwords, localK u
    0 ≤ K ∧ ∀ u, u.Sublist word →
      ‖((L i).raw t.sign ⟨t.band.castSucc, if left then q.1 else q.2⟩).jet u z‖ ≤
        K * Real.exp (rate *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  dsimp only
  let lower := childLowerBound (if left then T₁.atlas.tree else T₂.atlas.tree)
    t.sign t.band (if left then q.1 else q.2)
  let rate := max 0 (2 * η - lower)
  let Uwords := word.sublists.toFinset
  let localK (u : List (ComplexDerivativeSlot (n + k))) :=
    Ktr + ∑ a : tr.truncation.terms,
      (2 : ℝ) ^ u.length *
        ((wordSplits u).map fun qp =>
          Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1
            a.val Bweight D).sum * Real.exp G
  let K := ∑ u ∈ Uwords, localK u
  have hlocalK_nonneg (u : List (ComplexDerivativeSlot (n + k))) : 0 ≤ localK u := by
    dsimp [localK]
    have hsum (a : tr.truncation.terms) :
        0 ≤ ((wordSplits u).map fun qp =>
          Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1
            a.val Bweight D).sum := by
      apply List.sum_nonneg
      intro f hf
      obtain ⟨qp, hqp, rfl⟩ := List.mem_map.mp hf
      exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg _ _ _ _ _ _
    exact add_nonneg hKtr (Finset.sum_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (by positivity) (hsum a)) (Real.exp_nonneg _))
  have hK_nonneg : 0 ≤ K := by
    dsimp [K]
    exact Finset.sum_nonneg fun u _ => hlocalK_nonneg u
  refine ⟨hK_nonneg, ?_⟩
  intro u hu
  have hmemU : u ∈ Uwords := by
    dsimp [Uwords]
    exact List.mem_toFinset.mpr (List.mem_sublists.mpr hu)
  have hlocalBound := product_factor_transition_parent_norm_bound T₁ T₂ left
    (L := L) (t := t) ht hq tr η G Bweight D u
    (by
      have hsub := (factorRequest T₁.atlas T₂.atlas left R).derivatives_sublist
        word hword u hu
      exact hsub)
    hz covered hfloor (fun a v hv => hChild a v (hv.trans hu))
    (fun c v hv => hWeight c v (hv.trans hu)) hReady
  have hlocalKle : localK u ≤ K := by
    dsimp [K]
    exact Finset.single_le_sum (fun v _ => hlocalK_nonneg v) hmemU
  have hlocalBound' :
      ‖((L i).raw t.sign ⟨t.band.castSucc, if left then q.1 else q.2⟩).jet u z‖ ≤
        localK u * Real.exp (rate *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
    simpa [localK, lower, rate] using hlocalBound
  calc
    _ ≤ localK u * Real.exp (rate *
        (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := hlocalBound'
    _ ≤ K * Real.exp (rate *
        (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
      mul_le_mul_of_nonneg_right hlocalKle (Real.exp_nonneg _)

private theorem product_transition_retained_pairs_regroup
    {R : PacketRequest m n k b} {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {τ : PrefixTruncation (productAtlas hN₁ hN₂).tree
      t.sign t.band t.prefixValues t.budget}
    (hτ : τ = sourcePrefixTruncation (productAtlas hN₁ hN₂).tree
      t.sign t.band t.prefixValues t.budget)
    (hTree : (productAtlas hN₁ hN₂).tree =
      rawProductTree T₁.atlas.tree T₂.atlas.tree)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L₁ : ∀ i, TailEvalOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R))
      T₁.atlas (E i)}
    {L₂ : ∀ i, TailEvalOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R))
      T₂.atlas (E i)}
    {H₁ H₂ : RateThreshold m} {K₁ K₂ : ℝ}
    (tr₁ : ∀ q : RawProductIndex T₁.atlas.coefficientFamily
        T₂.atlas.coefficientFamily t.sign t.band.castSucc t.prefixValues,
      TailTransitionOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R))
        T₁.atlas A E L₁ (productFactorTransitionRequest T₁ T₂ true t q.val) H₁ K₁)
    (tr₂ : ∀ q : RawProductIndex T₁.atlas.coefficientFamily
        T₂.atlas.coefficientFamily t.sign t.band.castSucc t.prefixValues,
      TailTransitionOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R))
        T₂.atlas A E L₂ (productFactorTransitionRequest T₁ T₂ false t q.val) H₂ K₂)
    (value : Space (t.band.val + 1) × Space (t.band.val + 1) → ℂ) :
    (∑ c ∈ τ.terms,
      ∑ u : RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
        t.sign (nextLevel t.band) (Fin.snoc t.prefixValues c), value u.val) =
      ∑ q : RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
        t.sign t.band.castSucc t.prefixValues,
        ∑ a ∈ (tr₁ q).truncation.terms,
          ∑ b ∈ (tr₂ q).truncation.terms,
            if a + b ∈ τ.terms then
              value (Fin.snoc q.val.1 a, Fin.snoc q.val.2 b) else 0 := by
  classical
  let output := τ.terms
  let Parent := RawProductIndex T₁.atlas.coefficientFamily
    T₂.atlas.coefficientFamily t.sign t.band.castSucc t.prefixValues
  let Achild : Parent → Type := fun q => {a : ℝ // a ∈ (tr₁ q).truncation.terms}
  let Base := Σ q : Parent, Achild q
  let Bchild : Base → Type := fun x =>
    {b : ℝ // b ∈ ((tr₂ x.1).truncation.terms).filter
      (fun b => x.2.val + b ∈ output)}
  let OutputChild : {c : ℝ // c ∈ output} → Type := fun c =>
    RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
      t.sign (nextLevel t.band) (Fin.snoc t.prefixValues c.val)
  let Left := Σ c : {c : ℝ // c ∈ output}, OutputChild c
  let Right := Σ x : Base, Bchild x
  letI : Fintype Parent := inferInstance
  letI : ∀ q : Parent, Fintype (Achild q) := fun q =>
    Finset.fintypeCoeSort (tr₁ q).truncation.terms
  letI : Fintype Base := inferInstance
  letI : ∀ x : Base, Fintype (Bchild x) := fun x =>
    Finset.fintypeCoeSort (((tr₂ x.1).truncation.terms).filter
      (fun b => x.2.val + b ∈ output))
  letI : ∀ c : {c : ℝ // c ∈ output}, Fintype (OutputChild c) := fun c => inferInstance
  letI : Fintype Left := inferInstance
  letI : Fintype Right := inferInstance
  let leftWeight : Left → ℂ := fun x => value x.2.val
  let rightWeight : Right → ℂ := fun y =>
    value (Fin.snoc y.1.1.val.1 y.1.2.val, Fin.snoc y.1.1.val.2 y.2.val)
  let forward (x : Left) : Right := by
    let c := x.1
    let u := x.2
    have hterms : τ.terms =
        (sourcePrefixTruncation (rawProductTree T₁.atlas.tree T₂.atlas.tree)
          t.sign t.band t.prefixValues t.budget).terms := by
      rw [hτ, hTree]
    let cval : ℝ := c.val
    have hc : cval ∈
        (sourcePrefixTruncation (rawProductTree T₁.atlas.tree T₂.atlas.tree)
          t.sign t.band t.prefixValues t.budget).terms := by
      have hmem : cval ∈ τ.terms := by simpa [cval] using c.property
      rw [hterms] at hmem
      exact hmem
    let fib := productTransition_factor_coverage T₁ T₂ (t := t) cval hc u
    let q : Parent := ⟨(Fin.init u.val.1, Fin.init u.val.2), fib.1⟩
    have ha := product_factor_transition_contains_source_child T₁ T₂ true ht fib.1
      (tr₁ q) fib.2.1 fib.2.2.1
    have hb := product_factor_transition_contains_source_child T₁ T₂ false ht fib.1
      (tr₂ q) fib.2.2.2.1 fib.2.2.2.2
    have hraw := Hilbert16.PacketCalculus.rawProductIndex_mem
      T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily t.sign
      (nextLevel t.band) (Fin.snoc t.prefixValues cval) u
    have hsum : u.val.1 (Fin.last t.band.val) + u.val.2 (Fin.last t.band.val) = cval := by
      have h := congrFun hraw.2.2 (Fin.last t.band.val)
      have hlast : (Fin.snoc t.prefixValues cval : Space (t.band.val + 1))
          (Fin.last t.band.val) = cval := by simp
      have h' := h.trans hlast
      change u.val.1 (Fin.last t.band.val) + u.val.2 (Fin.last t.band.val) = cval at h'
      exact h'
    let a : Achild q := ⟨u.val.1 (Fin.last t.band.val), ha⟩
    let base : Base := ⟨q, a⟩
    let b : Bchild base := ⟨u.val.2 (Fin.last t.band.val), by
      apply Finset.mem_filter.mpr
      refine ⟨hb, ?_⟩
      change a.val + u.val.2 (Fin.last t.band.val) ∈ τ.terms
      rw [hsum]
      exact c.property⟩
    exact ⟨base, b⟩
  let backward (y : Right) : Left := by
    let q := y.1.1
    let a := y.1.2
    let b := y.2
    have hb := Finset.mem_filter.mp b.property
    let cval : ℝ := a.val + b.val
    have hc : cval ∈ output := by simpa [cval, a] using hb.2
    have hparent : q.val ∈ rawPrefixProductFiber T₁.atlas.tree T₂.atlas.tree
        t.sign (Nat.le_of_lt t.band.isLt) t.prefixValues := by
      simpa [Parent, prodFiber, rawProductFiberFinset, PacketAtlas.coefficientFamily] using q.property
    have haSource : a.val ∈ factorSourceChildren T₁.atlas T₂.atlas true t q.val := by
      have hsub := Hilbert16.PacketCalculus.SourceAlgebra.truncation_terms_subset_source
        (tr₁ q).truncation (tr₁ q).truncation_terms
      simpa [factorSourceChildren, productFactorTransitionRequest] using hsub a.property
    have hbSource : b.val ∈ factorSourceChildren T₁.atlas T₂.atlas false t q.val := by
      have hsub := Hilbert16.PacketCalculus.SourceAlgebra.truncation_terms_subset_source
        (tr₂ q).truncation (tr₂ q).truncation_terms
      simpa [factorSourceChildren, productFactorTransitionRequest] using hsub hb.1
    have haTree : a.val ∈ T₁.atlas.tree.children t.sign t.band q.val.1 := by
      have hterms := ((sourcePrefixTruncation T₁.atlas.tree t.sign t.band q.val.1
        (factorBudget T₁.atlas T₂.atlas true t q.val)).exact_terms a.val).mp
        (by simpa [factorSourceChildren] using haSource)
      exact hterms.1
    have hbTree : b.val ∈ T₂.atlas.tree.children t.sign t.band q.val.2 := by
      have hterms := ((sourcePrefixTruncation T₂.atlas.tree t.sign t.band q.val.2
        (factorBudget T₁.atlas T₂.atlas false t q.val)).exact_terms b.val).mp
        (by simpa [factorSourceChildren] using hbSource)
      exact hterms.1
    have huRaw : (Fin.snoc q.val.1 a.val, Fin.snoc q.val.2 b.val) ∈
        rawPrefixProductFiber T₁.atlas.tree T₂.atlas.tree t.sign
          (by omega : t.band.val + 1 ≤ m) (Fin.snoc t.prefixValues cval) := by
      apply (rawPrefixProductFiber_snoc_iff T₁.atlas.tree T₂.atlas.tree t.sign
        t.band t.prefixValues cval (by omega) q.val.1 q.val.2 a.val b.val).mpr
      exact ⟨hparent, haTree, hbTree, rfl⟩
    have huFin : (Fin.snoc q.val.1 a.val, Fin.snoc q.val.2 b.val) ∈
        rawProductFiberFinset T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
          t.sign (nextLevel t.band) (Fin.snoc t.prefixValues cval) := by
      change (Fin.snoc q.val.1 a.val, Fin.snoc q.val.2 b.val) ∈
        (finite_rawPrefixProductFiber T₁.atlas.tree T₂.atlas.tree t.sign
          (Nat.le_of_lt_succ (nextLevel t.band).isLt)
          (Fin.snoc t.prefixValues cval)).toFinset
      exact (finite_rawPrefixProductFiber T₁.atlas.tree T₂.atlas.tree t.sign
        (Nat.le_of_lt_succ (nextLevel t.band).isLt)
        (Fin.snoc t.prefixValues cval)).mem_toFinset.mpr huRaw
    let u : OutputChild ⟨cval, hc⟩ :=
      ⟨(Fin.snoc q.val.1 a.val, Fin.snoc q.val.2 b.val), huFin⟩
    exact ⟨⟨cval, hc⟩, u⟩
  have hleft : ∀ x : Left, backward (forward x) = x := by
    intro x
    rcases x with ⟨c, u⟩
    have hterms : τ.terms =
        (sourcePrefixTruncation (rawProductTree T₁.atlas.tree T₂.atlas.tree)
          t.sign t.band t.prefixValues t.budget).terms := by rw [hτ, hTree]
    have hcSource : c.val ∈
        (sourcePrefixTruncation (rawProductTree T₁.atlas.tree T₂.atlas.tree)
          t.sign t.band t.prefixValues t.budget).terms := by
      have hmem : c.val ∈ τ.terms := c.property
      rw [hterms] at hmem
      exact hmem
    have hc := productTransition_factor_coverage T₁ T₂ (t := t) c.val hcSource u
    have hraw := Hilbert16.PacketCalculus.rawProductIndex_mem
      T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily t.sign
      (nextLevel t.band) (Fin.snoc t.prefixValues c.val) u
    have hsum : u.val.1 (Fin.last t.band.val) + u.val.2 (Fin.last t.band.val) = c.val := by
      have h := congrFun hraw.2.2 (Fin.last t.band.val)
      have hlast : (Fin.snoc t.prefixValues c.val : Space (t.band.val + 1))
          (Fin.last t.band.val) = c.val := by simp
      have h' := h.trans hlast
      change u.val.1 (Fin.last t.band.val) + u.val.2 (Fin.last t.band.val) = c.val at h'
      exact h'
    have hsnocL : Fin.snoc (Fin.init u.val.1)
        (u.val.1 (Fin.last t.band.val)) = u.val.1 := Fin.snoc_init_self _
    have hsnocR : Fin.snoc (Fin.init u.val.2)
        (u.val.2 (Fin.last t.band.val)) = u.val.2 := Fin.snoc_init_self _
    ext <;> simp [forward, backward, Left, Right, Base, Achild, Bchild, OutputChild,
      Parent, hsum, hsnocL, hsnocR, Fin.snoc_last, Fin.snoc_init_self] <;>
      first | exact congrFun hsnocL _ | exact congrFun hsnocR _ | rfl
  have hright : ∀ y : Right, forward (backward y) = y := by
    intro y
    rcases y with ⟨x, b⟩
    rcases x with ⟨q, a⟩
    have hinitA : Fin.init (Fin.snoc q.val.1 a.val : Space (t.band.val + 1)) = q.val.1 := by simp
    have hinitB : Fin.init (Fin.snoc q.val.2 b.val : Space (t.band.val + 1)) = q.val.2 := by simp
    have hlastA : (Fin.snoc q.val.1 a.val : Space (t.band.val + 1))
        (Fin.last t.band.val) = a.val := by simp
    have hlastB : (Fin.snoc q.val.2 b.val : Space (t.band.val + 1))
        (Fin.last t.band.val) = b.val := by simp
    ext <;> simp [forward, backward, Left, Right, Base, Achild, Bchild, OutputChild,
      Parent, Fin.snoc_init_self, Fin.snoc_last, Fin.init_snoc, hinitA, hinitB, hlastA, hlastB] <;>
      first | exact congrFun hinitA _ | exact congrFun hinitB _ | exact hlastA | exact hlastB | rfl
  have hbij : Function.Bijective forward := by
    constructor
    · intro x₁ x₂ heq
      calc
        x₁ = backward (forward x₁) := (hleft x₁).symm
        _ = backward (forward x₂) := congrArg backward heq
        _ = x₂ := hleft x₂
    · intro y
      exact ⟨backward y, hright y⟩
  have hweights : ∀ x : Left, leftWeight x = rightWeight (forward x) := by
    intro x
    rcases x with ⟨c, u⟩
    have hsnocL : Fin.snoc (Fin.init u.val.1)
        (u.val.1 (Fin.last t.band.val)) = u.val.1 := Fin.snoc_init_self _
    have hsnocR : Fin.snoc (Fin.init u.val.2)
        (u.val.2 (Fin.last t.band.val)) = u.val.2 := Fin.snoc_init_self _
    dsimp [leftWeight, rightWeight, forward]
    rw [hsnocL, hsnocR]
    rfl
  have hleftSum :
      (∑ c ∈ τ.terms,
        ∑ u : RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
          t.sign (nextLevel t.band) (Fin.snoc t.prefixValues c), value u.val) =
        ∑ x : Left, leftWeight x := by
    rw [← Finset.sum_attach output]
    rw [Finset.sum_sigma']
    simp [Left, OutputChild, output, leftWeight, ← Finset.univ_eq_attach]
  have hrightSum :
      (∑ q : Parent,
        ∑ a ∈ (tr₁ q).truncation.terms,
          ∑ b ∈ (tr₂ q).truncation.terms,
            if a + b ∈ τ.terms then
              value (Fin.snoc q.val.1 a, Fin.snoc q.val.2 b) else 0) =
        ∑ y : Right, rightWeight y := by
    simp_rw [← Finset.sum_filter]
    calc
      _ = ∑ q : Parent, ∑ a : Achild q, ∑ b : Bchild ⟨q, a⟩,
          value (Fin.snoc q.val.1 a.val, Fin.snoc q.val.2 b.val) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [← Finset.sum_attach (s := (tr₁ q).truncation.terms)]
        simp only [Achild, Finset.attach_eq_univ]
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_attach
          (s := ((tr₂ q).truncation.terms).filter (fun b => a.val + b ∈ output))]
        simp only [Bchild, Finset.attach_eq_univ]
      _ = ∑ y : Right, rightWeight y := by
        rw [Finset.sum_sigma']
        rw [Finset.sum_sigma']
        simp [Right, Base, rightWeight, Finset.univ_sigma_univ]
  calc
    _ = ∑ x : Left, leftWeight x := hleftSum
    _ = ∑ y : Right, rightWeight y :=
      Fintype.sum_bijective forward hbij leftWeight rightWeight hweights
    _ = _ := hrightSum.symm

private theorem productTransition_list_sum_finset_comm {α β : Type*}
    (l : List α) (s : Finset β) (f : α → β → ℂ) :
    (l.map fun x => ∑ y ∈ s, f x y).sum =
      ∑ y ∈ s, (l.map fun x => f x y).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private theorem productTransition_attach_sum {α β : Type*} [AddCommMonoid β]
    (s : Finset α) (f : α → β) :
    (∑ x ∈ s.attach, f x.1) = ∑ x ∈ s, f x := by
  exact Finset.sum_attach s f

set_option maxHeartbeats 4000000 in
private theorem product_transition_output_child_terms_regroup
    {R W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (L₁ : ∀ i, TailEvalOn
      (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas (E i))
    (L₂ : ∀ i, TailEvalOn
      (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas (E i))
    (Lp : ∀ i, TailEvalOn (tailRequested p (π + π') R)
      (productAtlas hN₁ hN₂) (E i))
    (hEval : ∀ i, ProductEvalSpec hN₁ hN₂ (L₁ i) (L₂ i) (Lp i))
    {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {τ : PrefixTruncation (productAtlas hN₁ hN₂).tree
      t.sign t.band t.prefixValues t.budget}
    (hτ : τ = sourcePrefixTruncation (productAtlas hN₁ hN₂).tree
      t.sign t.band t.prefixValues t.budget)
    (hTree : (productAtlas hN₁ hN₂).tree =
      rawProductTree T₁.atlas.tree T₂.atlas.tree)
    {i : ι} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (cover₁ : FactorReadsAt (L₁ i) z) (cover₂ : FactorReadsAt (L₂ i) z)
    (w : ProductTransitionLocalWitness (L := Lp) t τ i z hz)
    {H₁ H₂ : RateThreshold m} {K₁ K₂ : ℝ}
    (tr₁ : ∀ q : RawProductIndex T₁.atlas.coefficientFamily
        T₂.atlas.coefficientFamily t.sign t.band.castSucc t.prefixValues,
      TailTransitionOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R))
        T₁.atlas A E L₁ (productFactorTransitionRequest T₁ T₂ true t q.val) H₁ K₁)
    (tr₂ : ∀ q : RawProductIndex T₁.atlas.coefficientFamily
        T₂.atlas.coefficientFamily t.sign t.band.castSucc t.prefixValues,
      TailTransitionOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R))
        T₂.atlas A E L₂ (productFactorTransitionRequest T₁ T₂ false t q.val) H₂ K₂)
    (hchildNe : ∀ c : ℝ, PacketLabel.child t.band t.prefixValues c ≠
      (⟨p.castSucc, π + π'⟩ : PacketLabel m))
    (word : List (ComplexDerivativeSlot (n + k))) :
    (∑ c : τ.terms,
      ((wordSplits word).map fun qp =>
        transitionWeightJet (E i) t.sign t.band c.val qp.1 z *
          complexIndependentJet qp.2
            (((productAtlas hN₁ hN₂).raw t.sign
              (PacketLabel.child t.band t.prefixValues c.val)).value (w.child c))
            ((A.test i).input z)).sum) =
      ∑ q : RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
        t.sign t.band.castSucc t.prefixValues,
        ∑ a ∈ (tr₁ q).truncation.terms,
          ∑ b ∈ (tr₂ q).truncation.terms,
            if a + b ∈ τ.terms then
              ((wordSplits word).map fun qp =>
                transitionWeightJet (E i) t.sign t.band (a + b) qp.1 z *
                  ((wordSplits qp.2).map fun vw =>
                    ((L₁ i).raw t.sign (PacketLabel.child t.band q.val.1 a)).jet vw.1 z *
                      ((L₂ i).raw t.sign (PacketLabel.child t.band q.val.2 b)).jet vw.2 z).sum).sum
            else 0 := by
  classical
  let ChildIndex (c : ℝ) := RawProductIndex T₁.atlas.coefficientFamily
    T₂.atlas.coefficientFamily t.sign (nextLevel t.band) (Fin.snoc t.prefixValues c)
  let pairJet (q : Space t.band.val × Space t.band.val) (a b : ℝ) :=
    ((wordSplits word).map fun qp =>
      transitionWeightJet (E i) t.sign t.band (a + b) qp.1 z *
        ((wordSplits qp.2).map fun vw =>
          ((L₁ i).raw t.sign (PacketLabel.child t.band q.1 a)).jet vw.1 z *
            ((L₂ i).raw t.sign (PacketLabel.child t.band q.2 b)).jet vw.2 z).sum).sum
  let value (v : Space (t.band.val + 1) × Space (t.band.val + 1)) :=
    pairJet (Fin.init v.1, Fin.init v.2)
      (v.1 (Fin.last t.band.val)) (v.2 (Fin.last t.band.val))
  have hterm (c : τ.terms) :
      ((wordSplits word).map fun qp =>
        transitionWeightJet (E i) t.sign t.band c.val qp.1 z *
          complexIndependentJet qp.2
            (((productAtlas hN₁ hN₂).raw t.sign
              (PacketLabel.child t.band t.prefixValues c.val)).value (w.child c))
            ((A.test i).input z)).sum =
        ∑ u : ChildIndex c.val, pairJet (Fin.init u.val.1, Fin.init u.val.2)
          (u.val.1 (Fin.last t.band.val)) (u.val.2 (Fin.last t.band.val)) := by
    let childConv (u : ChildIndex c.val) (v : List (ComplexDerivativeSlot (n + k))) :=
      ((wordSplits v).map fun vw =>
        ((L₁ i).raw t.sign ⟨nextLevel t.band, u.val.1⟩).jet vw.1 z *
          ((L₂ i).raw t.sign ⟨nextLevel t.band, u.val.2⟩).jet vw.2 z).sum
    calc
      _ = ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band c.val qp.1 z *
            ∑ u : ChildIndex c.val, childConv u qp.2).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro qp _
        rw [product_transition_child_representative_jet T₁ T₂ hN₁ hN₂
          L₁ L₂ Lp hEval ht hτ hTree hz cover₁ cover₂ w tr₁ tr₂ hchildNe c qp.2]
      _ = ∑ u : ChildIndex c,
            ((wordSplits word).map fun qp =>
              transitionWeightJet (E i) t.sign t.band c.val qp.1 z *
                childConv u qp.2).sum := by
        calc
          _ = ((wordSplits word).map fun qp =>
                ∑ u : ChildIndex c,
                  transitionWeightJet (E i) t.sign t.band c.val qp.1 z *
                    childConv u qp.2).sum := by
                  apply congrArg List.sum
                  apply List.map_congr_left
                  intro qp _
                  rw [Finset.mul_sum]
          _ = _ := by
                simpa using productTransition_list_sum_finset_comm (wordSplits word)
                  Finset.univ (fun qp u =>
                    transitionWeightJet (E i) t.sign t.band c.val qp.1 z * childConv u qp.2)
      _ = ∑ u : ChildIndex c,
            pairJet (Fin.init u.val.1, Fin.init u.val.2)
              (u.val.1 (Fin.last t.band.val)) (u.val.2 (Fin.last t.band.val)) := by
        apply Finset.sum_congr rfl
        intro u _
        let leftChild := u.val.1 (Fin.last t.band.val)
        let rightChild := u.val.2 (Fin.last t.band.val)
        have hraw := Hilbert16.PacketCalculus.rawProductIndex_mem
          T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily t.sign
          (nextLevel t.band) (Fin.snoc t.prefixValues c.val) u
        have hsum : leftChild + rightChild = c.val := by
          have h := congrFun hraw.2.2 (Fin.last t.band.val)
          have hlast : (Fin.snoc t.prefixValues c.val : Space (t.band.val + 1))
              (Fin.last t.band.val) = c.val := by simp
          dsimp [leftChild, rightChild]
          exact h.trans hlast
        have hleftLabel : PacketLabel.child t.band (Fin.init u.val.1) leftChild =
            ⟨nextLevel t.band, u.val.1⟩ := by
          apply Sigma.ext
          · apply Fin.ext
            simp [PacketLabel.child, nextLevel]
          · simp [PacketLabel.child, nextLevel, leftChild, Fin.snoc_init_self]
        have hrightLabel : PacketLabel.child t.band (Fin.init u.val.2) rightChild =
            ⟨nextLevel t.band, u.val.2⟩ := by
          apply Sigma.ext
          · apply Fin.ext
            simp [PacketLabel.child, nextLevel]
          · simp [PacketLabel.child, nextLevel, rightChild, Fin.snoc_init_self]
        unfold pairJet childConv
        apply congrArg List.sum
        apply List.map_congr_left
        intro qp _
        rw [hsum, hleftLabel, hrightLabel]
  have hleftSum :
      (∑ c : τ.terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet (E i) t.sign t.band c.val qp.1 z *
            complexIndependentJet qp.2
              (((productAtlas hN₁ hN₂).raw t.sign
                (PacketLabel.child t.band t.prefixValues c.val)).value (w.child c))
              ((A.test i).input z)).sum) =
      ∑ c ∈ τ.terms, ∑ u : ChildIndex c, value u.val := by
    rw [Finset.univ_eq_attach]
    rw [← Finset.sum_attach (s := τ.terms)]
    apply Finset.sum_congr rfl
    intro c hc
    simpa [value] using hterm c
  have hregroup := product_transition_retained_pairs_regroup T₁ T₂ hN₁ hN₂
    (R := R) ht hτ hTree tr₁ tr₂ value
  calc
    _ = ∑ c ∈ τ.terms, ∑ u : RawProductIndex T₁.atlas.coefficientFamily
          T₂.atlas.coefficientFamily t.sign (nextLevel t.band) (Fin.snoc t.prefixValues c),
          value u.val := hleftSum
    _ = ∑ q : RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily
          t.sign t.band.castSucc t.prefixValues,
        ∑ a ∈ (tr₁ q).truncation.terms,
          ∑ b ∈ (tr₂ q).truncation.terms,
            if a + b ∈ τ.terms then
              value (Fin.snoc q.val.1 a, Fin.snoc q.val.2 b) else 0 := hregroup
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q hq
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      split_ifs with hkeep
      · have hinitL : Fin.init (Fin.snoc q.val.1 a : Space (t.band.val + 1)) = q.val.1 := by
          simp
        have hinitR : Fin.init (Fin.snoc q.val.2 b : Space (t.band.val + 1)) = q.val.2 := by
          simp
        have hlastL : (Fin.snoc q.val.1 a : Space (t.band.val + 1))
            (Fin.last t.band.val) = a := by simp
        have hlastR : (Fin.snoc q.val.2 b : Space (t.band.val + 1))
            (Fin.last t.band.val) = b := by simp
        dsimp [value, pairJet, PacketLabel.child]
        rw [hinitL, hlastL, hinitR, hlastR]
      · rfl

private def productTransition_wordConvolution {d : ℕ}
    (f g : List (ComplexDerivativeSlot d) → ℂ)
    (word : List (ComplexDerivativeSlot d)) : ℂ :=
  ((wordSplits word).map fun uv => f uv.1 * g uv.2).sum

private theorem productTransition_wordConvolution_cons {d : ℕ}
    (f g : List (ComplexDerivativeSlot d) → ℂ)
    (slot : ComplexDerivativeSlot d) (word : List (ComplexDerivativeSlot d)) :
    productTransition_wordConvolution f g (slot :: word) =
      productTransition_wordConvolution (fun u => f (slot :: u)) g word +
        productTransition_wordConvolution f (fun v => g (slot :: v)) word := by
  simp [productTransition_wordConvolution, wordSplits, List.map_append,
    List.sum_append, List.map_map, Function.comp_def]

private theorem productTransition_wordConvolution_add_left {d : ℕ}
    (f g h : List (ComplexDerivativeSlot d) → ℂ)
    (word : List (ComplexDerivativeSlot d)) :
    productTransition_wordConvolution (fun u => f u + g u) h word =
      productTransition_wordConvolution f h word + productTransition_wordConvolution g h word := by
  unfold productTransition_wordConvolution
  generalize hL : wordSplits word = L
  clear hL
  induction L with
  | nil => simp
  | cons uv tail ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      dsimp at ih
      simp only [add_mul] at ih
      rw [ih]
      ring

private theorem productTransition_wordConvolution_add_right {d : ℕ}
    (f g h : List (ComplexDerivativeSlot d) → ℂ)
    (word : List (ComplexDerivativeSlot d)) :
    productTransition_wordConvolution f (fun u => g u + h u) word =
      productTransition_wordConvolution f g word + productTransition_wordConvolution f h word := by
  unfold productTransition_wordConvolution
  generalize hL : wordSplits word = L
  clear hL
  induction L with
  | nil => simp
  | cons uv tail ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      dsimp at ih
      simp only [mul_add] at ih
      rw [ih]
      ring

private theorem productTransition_wordSplits_weight_pair_exchange {d : ℕ}
    (word : List (ComplexDerivativeSlot d))
    (A B F G : List (ComplexDerivativeSlot d) → ℂ) :
    ((wordSplits word).map fun uv =>
      ((wordSplits uv.1).map fun ab => A ab.1 * F ab.2).sum *
        ((wordSplits uv.2).map fun cd => B cd.1 * G cd.2).sum).sum =
      ((wordSplits word).map fun uv =>
        ((wordSplits uv.1).map fun ab => A ab.1 * B ab.2).sum *
          ((wordSplits uv.2).map fun cd => F cd.1 * G cd.2).sum).sum := by
  change productTransition_wordConvolution
      (productTransition_wordConvolution A F)
      (productTransition_wordConvolution B G) word =
    productTransition_wordConvolution
      (productTransition_wordConvolution A B)
      (productTransition_wordConvolution F G) word
  induction word generalizing A B F G with
  | nil => simp [productTransition_wordConvolution, wordSplits] <;> ring
  | cons slot word ih =>
      rw [productTransition_wordConvolution_cons, productTransition_wordConvolution_cons]
      have hAF : (fun u => productTransition_wordConvolution A F (slot :: u)) =
          (fun u => productTransition_wordConvolution (fun a => A (slot :: a)) F u +
            productTransition_wordConvolution A (fun f => F (slot :: f)) u) := by
        funext u
        exact productTransition_wordConvolution_cons A F slot u
      have hBG : (fun u => productTransition_wordConvolution B G (slot :: u)) =
          (fun u => productTransition_wordConvolution (fun b => B (slot :: b)) G u +
            productTransition_wordConvolution B (fun g => G (slot :: g)) u) := by
        funext u
        exact productTransition_wordConvolution_cons B G slot u
      have hAB : (fun u => productTransition_wordConvolution A B (slot :: u)) =
          (fun u => productTransition_wordConvolution (fun a => A (slot :: a)) B u +
            productTransition_wordConvolution A (fun b => B (slot :: b)) u) := by
        funext u
        exact productTransition_wordConvolution_cons A B slot u
      have hFG : (fun u => productTransition_wordConvolution F G (slot :: u)) =
          (fun u => productTransition_wordConvolution (fun f => F (slot :: f)) G u +
            productTransition_wordConvolution F (fun g => G (slot :: g)) u) := by
        funext u
        exact productTransition_wordConvolution_cons F G slot u
      rw [hAF, productTransition_wordConvolution_add_left,
        hBG, productTransition_wordConvolution_add_right,
        hAB, productTransition_wordConvolution_add_left,
        hFG, productTransition_wordConvolution_add_right]
      rw [ih (fun a => A (slot :: a)) B F G,
        ih A B (fun f => F (slot :: f)) G,
        ih A (fun b => B (slot :: b)) F G,
        ih A B F (fun g => G (slot :: g))]
      ring

private theorem productTransition_finite_weighted_expansion_product
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m)
    (leftSet rightSet : Finset ℝ)
    (left : leftSet → List (ComplexDerivativeSlot (n + k)) → ℂ)
    (right : rightSet → List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ (T.geometry.room sign j).domain) :
    ((wordSplits word).map fun uv =>
      (∑ a ∈ leftSet.attach, ((wordSplits uv.1).map fun vw =>
        transitionWeightJet E sign j a.val vw.1 z * left a vw.2).sum) *
      (∑ c ∈ rightSet.attach, ((wordSplits uv.2).map fun vw =>
        transitionWeightJet E sign j c.val vw.1 z * right c vw.2).sum)).sum =
      ∑ a ∈ leftSet.attach, ∑ c ∈ rightSet.attach,
        ((wordSplits word).map fun uv =>
          transitionWeightJet E sign j (a.val + c.val) uv.1 z *
            ((wordSplits uv.2).map fun vw => left a vw.1 * right c vw.2).sum).sum := by
  have probe_list_sum_finset_comm {ι κ : Type} (l : List ι) (s : Finset κ)
      (f : ι → κ → ℂ) :
      (l.map fun x => ∑ i ∈ s, f x i).sum = ∑ i ∈ s, (l.map fun x => f x i).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
  simp only [Finset.sum_mul_sum, probe_list_sum_finset_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  rw [productTransition_wordSplits_weight_pair_exchange word
    (fun w => transitionWeightJet E sign j a.val w z)
    (fun w => transitionWeightJet E sign j c.val w z) (left a) (right c)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro uv huv
  rw [Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJet_add E sign j
    a.val c.val uv.1 hz]

private theorem productTransition_list_sum_sub {α : Type*}
    (l : List α) (f g : α → ℂ) :
    (l.map f).sum - (l.map g).sum = (l.map fun x => f x - g x).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
      simp only [List.map_cons, List.sum_cons]
      calc
        _ = (f x - g x) + ((List.map f l).sum - (List.map g l).sum) := by ring
        _ = _ := by rw [ih]

private theorem product_transition_split_remainder_bound
    {d : ℕ} (word : List (ComplexDerivativeSlot d)) (S M C₁ C₂ : ℝ)
    (Kr₁ Kg Kp₁ Kr₂ : ℝ)
    (F₁ F₂ R₁ R₂ P₁ P₂ : List (ComplexDerivativeSlot d) → ℂ)
    (hF₁ : ∀ uv ∈ wordSplits word, F₁ uv.1 = R₁ uv.1 + P₁ uv.1)
    (hF₂ : ∀ uv ∈ wordSplits word, F₂ uv.2 = R₂ uv.2 + P₂ uv.2)
    (hR₁ : ∀ uv ∈ wordSplits word,
      ‖R₁ uv.1‖ ≤ Kr₁ * Real.exp (-(M + C₂) * S))
    (hF₂bound : ∀ uv ∈ wordSplits word,
      ‖F₂ uv.2‖ ≤ Kg * Real.exp (C₂ * S))
    (hP₁bound : ∀ uv ∈ wordSplits word,
      ‖P₁ uv.1‖ ≤ Kp₁ * Real.exp (C₁ * S))
    (hR₂ : ∀ uv ∈ wordSplits word,
      ‖R₂ uv.2‖ ≤ Kr₂ * Real.exp (-(M + C₁) * S))
    (hKr₁ : 0 ≤ Kr₁) (hKg : 0 ≤ Kg) (hKp₁ : 0 ≤ Kp₁) (hKr₂ : 0 ≤ Kr₂) :
    ‖((wordSplits word).map fun uv => F₁ uv.1 * F₂ uv.2).sum -
        ((wordSplits word).map fun uv => P₁ uv.1 * P₂ uv.2).sum‖ ≤
      (2 : ℝ) ^ word.length * (Kr₁ * Kg + Kp₁ * Kr₂) * Real.exp (-M * S) := by
  have hpoint (uv : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d))
      (huv : uv ∈ wordSplits word) :
      F₁ uv.1 * F₂ uv.2 - P₁ uv.1 * P₂ uv.2 =
        R₁ uv.1 * F₂ uv.2 + P₁ uv.1 * R₂ uv.2 := by
    rw [hF₁ uv huv, hF₂ uv huv]
    ring
  have hid :
      ((wordSplits word).map fun uv => F₁ uv.1 * F₂ uv.2).sum -
          ((wordSplits word).map fun uv => P₁ uv.1 * P₂ uv.2).sum =
        ((wordSplits word).map fun uv =>
          R₁ uv.1 * F₂ uv.2 + P₁ uv.1 * R₂ uv.2).sum := by
    rw [productTransition_list_sum_sub]
    apply congrArg List.sum
    apply List.map_congr_left
    intro uv huv
    exact hpoint uv huv
  have hterm : ∀ uv ∈ wordSplits word,
      ‖R₁ uv.1 * F₂ uv.2 + P₁ uv.1 * R₂ uv.2‖ ≤
        (Kr₁ * Kg + Kp₁ * Kr₂) * Real.exp (-M * S) := by
    intro uv huv
    have hleft : ‖R₁ uv.1 * F₂ uv.2‖ ≤
        Kr₁ * Kg * Real.exp (-M * S) := by
      rw [norm_mul]
      calc
        _ ≤ (Kr₁ * Real.exp (-(M + C₂) * S)) *
            (Kg * Real.exp (C₂ * S)) :=
              mul_le_mul (hR₁ uv huv) (hF₂bound uv huv)
                (norm_nonneg _) (mul_nonneg hKr₁ (Real.exp_nonneg _))
        _ = Kr₁ * Kg * Real.exp (-M * S) := by
          rw [mul_mul_mul_comm, ← Real.exp_add]
          congr 2
          ring
    have hright : ‖P₁ uv.1 * R₂ uv.2‖ ≤
        Kp₁ * Kr₂ * Real.exp (-M * S) := by
      rw [norm_mul]
      calc
        _ ≤ (Kp₁ * Real.exp (C₁ * S)) *
            (Kr₂ * Real.exp (-(M + C₁) * S)) :=
              mul_le_mul (hP₁bound uv huv) (hR₂ uv huv)
                (norm_nonneg _) (mul_nonneg hKp₁ (Real.exp_nonneg _))
        _ = Kp₁ * Kr₂ * Real.exp (-M * S) := by
          rw [mul_mul_mul_comm, ← Real.exp_add]
          congr 2
          ring
    calc
      _ ≤ ‖R₁ uv.1 * F₂ uv.2‖ + ‖P₁ uv.1 * R₂ uv.2‖ := norm_add_le _ _
      _ ≤ Kr₁ * Kg * Real.exp (-M * S) +
          Kp₁ * Kr₂ * Real.exp (-M * S) := add_le_add hleft hright
      _ = (Kr₁ * Kg + Kp₁ * Kr₂) * Real.exp (-M * S) := by ring
  rw [hid]
  refine (norm_list_sum_le_map _ _).trans ?_
  have h := list_sum_le_length_mul
    ((wordSplits word).map fun uv =>
      ‖R₁ uv.1 * F₂ uv.2 + P₁ uv.1 * R₂ uv.2‖)
    ((Kr₁ * Kg + Kp₁ * Kr₂) * Real.exp (-M * S)) (by
      intro x hx
      obtain ⟨uv, huv, rfl⟩ := List.mem_map.mp hx
      exact hterm uv huv)
  simpa only [List.length_map, wordSplits_card, Nat.cast_pow, Nat.cast_ofNat,
    mul_assoc] using h

private theorem product_transition_weighted_pair_jet_norm_le
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (a c : ℝ)
    (left right : List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    {M G₁ G₂ Kw : ℝ}
    (hS : 0 ≤ ((T.geometry.determination sign j).scale j z).re) (hKw : 0 ≤ Kw)
    (hmargin : M + 2 * (1 / 4 : ℝ) ≤ a + c)
    (hweight : ∀ u ∈ wordSplits word,
      ‖transitionWeightJet E sign j (a + c) u.1 z‖ ≤
        Kw * Real.exp (-((a + c) - 1 / 4) *
          ((T.geometry.determination sign j).scale j z).re))
    (hleft : ∀ u, u.Sublist word → ‖left u‖ ≤
      Real.exp (1 / 8 * ((T.geometry.determination sign j).scale j z).re + G₁))
    (hright : ∀ u, u.Sublist word → ‖right u‖ ≤
      Real.exp (1 / 8 * ((T.geometry.determination sign j).scale j z).re + G₂)) :
    ‖((wordSplits word).map fun uv =>
      transitionWeightJet E sign j (a + c) uv.1 z *
        ((wordSplits uv.2).map fun vw => left vw.1 * right vw.2).sum).sum‖ ≤
      ((2 : ℝ) ^ word.length * Kw *
        ((2 : ℝ) ^ word.length * Real.exp (G₁ + G₂))) * Real.exp
          (-M * ((T.geometry.determination sign j).scale j z).re) := by
  let childJet (v : List (ComplexDerivativeSlot (n + k))) :=
    ((wordSplits v).map fun vw => left vw.1 * right vw.2).sum
  have hchild : ∀ uv ∈ wordSplits word,
      ‖childJet uv.2‖ ≤
        ((2 : ℝ) ^ word.length) * Real.exp
          ((1 / 4 : ℝ) * ((T.geometry.determination sign j).scale j z).re + (G₁ + G₂)) := by
    intro uv huv
    have hterm : ∀ vw ∈ wordSplits uv.2,
        ‖left vw.1 * right vw.2‖ ≤ Real.exp
          ((1 / 4 : ℝ) * ((T.geometry.determination sign j).scale j z).re + (G₁ + G₂)) := by
      intro vw hvw
      have houter := Hilbert16.PacketCalculus.wordSplits_sublist word uv huv
      have hinner := Hilbert16.PacketCalculus.wordSplits_sublist uv.2 vw hvw
      have hleft' := hleft vw.1 (hinner.1.trans houter.2)
      have hright' := hright vw.2 (hinner.2.trans houter.2)
      rw [norm_mul]
      calc
        _ ≤ Real.exp (1 / 8 * ((T.geometry.determination sign j).scale j z).re + G₁) *
            Real.exp (1 / 8 * ((T.geometry.determination sign j).scale j z).re + G₂) :=
          mul_le_mul hleft' hright' (norm_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp
            ((1 / 4 : ℝ) * ((T.geometry.determination sign j).scale j z).re + (G₁ + G₂)) := by
          rw [← Real.exp_add]
          congr 1
          ring
    have hlen : (wordSplits uv.2).length ≤ (2 : ℕ) ^ word.length := by
      rw [Hilbert16.PacketCalculus.wordSplits_card]
      have hsub := (Hilbert16.PacketCalculus.wordSplits_sublist word uv huv).2
      exact Nat.pow_le_pow_right (by omega) hsub.length_le
    have hsum' := list_sum_le_length_mul
      ((wordSplits uv.2).map fun vw => ‖left vw.1 * right vw.2‖)
      (Real.exp ((1 / 4 : ℝ) * ((T.geometry.determination sign j).scale j z).re +
        (G₁ + G₂))) (by
        intro x hx
        obtain ⟨vw, hvw, rfl⟩ := List.mem_map.mp hx
        exact hterm vw hvw)
    have hsum'' :
        ((wordSplits uv.2).map fun vw => ‖left vw.1 * right vw.2‖).sum ≤
          ((wordSplits uv.2).length : ℝ) *
            Real.exp ((1 / 4 : ℝ) * ((T.geometry.determination sign j).scale j z).re +
              (G₁ + G₂)) := by
      simpa only [List.length_map] using hsum'
    calc
      _ ≤ ((wordSplits uv.2).length : ℝ) *
          Real.exp ((1 / 4 : ℝ) * ((T.geometry.determination sign j).scale j z).re +
            (G₁ + G₂)) :=
            (Hilbert16.PacketCalculus.norm_list_sum_le_map _ _).trans hsum''
      _ ≤ ((2 : ℝ) ^ word.length) *
          Real.exp ((1 / 4 : ℝ) * ((T.geometry.determination sign j).scale j z).re +
            (G₁ + G₂)) := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen)
              (Real.exp_nonneg _)
  let Kc := (2 : ℝ) ^ word.length * Real.exp (G₁ + G₂)
  have hKc : 0 ≤ Kc := by
    dsimp [Kc]
    positivity
  have hchild' : ∀ uv ∈ wordSplits word,
      ‖childJet uv.2‖ ≤
        Kc *
          Real.exp ((1 / 4 : ℝ) * ((T.geometry.determination sign j).scale j z).re) := by
    intro uv huv
    calc
      _ ≤ ((2 : ℝ) ^ word.length) *
          Real.exp ((1 / 4 : ℝ) * ((T.geometry.determination sign j).scale j z).re +
            (G₁ + G₂)) := hchild uv huv
      _ = _ := by rw [Real.exp_add]; dsimp [Kc]; ring
  have hweight' : ∀ uv ∈ wordSplits word,
      ‖transitionWeightJet E sign j (a + c) uv.1 z‖ ≤
        Kw * Real.exp (-((a + c) - 1 / 4) *
          ((T.geometry.determination sign j).scale j z).re) := hweight
  have hweighted := product_weighted_child_jet_norm_le E sign j (a + c) word z
    childJet hKw hKc hS hmargin hweight' hchild'
  simpa [childJet, Kc, mul_assoc, mul_left_comm, mul_comm] using hweighted

private theorem product_transition_omitted_pair_gap
    {R : PacketRequest m n k b} {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {τ : PrefixTruncation (productAtlas hN₁ hN₂).tree
      t.sign t.band t.prefixValues t.budget}
    (hτ : τ = sourcePrefixTruncation (productAtlas hN₁ hN₂).tree
      t.sign t.band t.prefixValues t.budget)
    (hTree : (productAtlas hN₁ hN₂).tree =
      rawProductTree T₁.atlas.tree T₂.atlas.tree)
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L₁ : ∀ i, TailEvalOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R))
      T₁.atlas (E i)}
    {L₂ : ∀ i, TailEvalOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R))
      T₂.atlas (E i)}
    {H₁ H₂ : RateThreshold m} {K₁ K₂ : ℝ}
    (tr₁ : ∀ q : RawProductIndex T₁.atlas.coefficientFamily
        T₂.atlas.coefficientFamily t.sign t.band.castSucc t.prefixValues,
      TailTransitionOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R))
        T₁.atlas A E L₁ (productFactorTransitionRequest T₁ T₂ true t q.val) H₁ K₁)
    (tr₂ : ∀ q : RawProductIndex T₁.atlas.coefficientFamily
        T₂.atlas.coefficientFamily t.sign t.band.castSucc t.prefixValues,
      TailTransitionOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R))
        T₂.atlas A E L₂ (productFactorTransitionRequest T₁ T₂ false t q.val) H₂ K₂)
    (q : RawProductIndex T₁.atlas.coefficientFamily
      T₂.atlas.coefficientFamily t.sign t.band.castSucc t.prefixValues)
    {a c : ℝ} (ha : a ∈ (tr₁ q).truncation.terms)
    (hc : c ∈ (tr₂ q).truncation.terms)
    (hnot : a + c ∉ τ.terms) :
    max 0 t.budget + 1 ≤ a + c := by
  classical
  have haSource : a ∈ factorSourceChildren T₁.atlas T₂.atlas true t q.val := by
    have hsub := Hilbert16.PacketCalculus.SourceAlgebra.truncation_terms_subset_source
      (tr₁ q).truncation (tr₁ q).truncation_terms
    simpa [factorSourceChildren, productFactorTransitionRequest] using hsub ha
  have hcSource : c ∈ factorSourceChildren T₁.atlas T₂.atlas false t q.val := by
    have hsub := Hilbert16.PacketCalculus.SourceAlgebra.truncation_terms_subset_source
      (tr₂ q).truncation (tr₂ q).truncation_terms
    simpa [factorSourceChildren, productFactorTransitionRequest] using hsub hc
  have haExact := ((sourcePrefixTruncation T₁.atlas.tree t.sign t.band q.val.1
      (factorBudget T₁.atlas T₂.atlas true t q.val)).exact_terms a).mp
    (by simpa [factorSourceChildren] using haSource)
  have hcExact := ((sourcePrefixTruncation T₂.atlas.tree t.sign t.band q.val.2
      (factorBudget T₁.atlas T₂.atlas false t q.val)).exact_terms c).mp
    (by simpa [factorSourceChildren] using hcSource)
  have hparent : q.val ∈ rawPrefixProductFiber T₁.atlas.tree T₂.atlas.tree
      t.sign (Nat.le_of_lt t.band.isLt) t.prefixValues := by
    simpa [prodFiber, rawProductFiberFinset, PacketAtlas.coefficientFamily] using q.property
  have hpair : (Fin.snoc q.val.1 a, Fin.snoc q.val.2 c) ∈
      rawPrefixProductFiber T₁.atlas.tree T₂.atlas.tree t.sign
        (by omega : t.band.val + 1 ≤ m) (Fin.snoc t.prefixValues (a + c)) := by
    apply (rawPrefixProductFiber_snoc_iff T₁.atlas.tree T₂.atlas.tree t.sign
      t.band t.prefixValues (a + c) (by omega) q.val.1 q.val.2 a c).mpr
    exact ⟨hparent, haExact.1, hcExact.1, rfl⟩
  have hchild : a + c ∈ (rawProductTree T₁.atlas.tree T₂.atlas.tree).children
      t.sign t.band t.prefixValues :=
    Hilbert16.PacketCalculus.rawProductChild_of_prefixFiber T₁.atlas.tree T₂.atlas.tree
      t.sign t.band t.prefixValues (a + c) hpair
  have hterms : τ.terms =
      (sourcePrefixTruncation (rawProductTree T₁.atlas.tree T₂.atlas.tree)
        t.sign t.band t.prefixValues t.budget).terms := by
    rw [hτ, hTree]
  have hnotSource : a + c ∉
      (sourcePrefixTruncation (rawProductTree T₁.atlas.tree T₂.atlas.tree)
        t.sign t.band t.prefixValues t.budget).terms := by
    intro hmem
    apply hnot
    rw [hterms]
    exact hmem
  have hlt : ¬ a + c < max 0 t.budget + 1 := by
    intro hlt
    apply hnotSource
    exact ((sourcePrefixTruncation (rawProductTree T₁.atlas.tree T₂.atlas.tree)
      t.sign t.band t.prefixValues t.budget).exact_terms (a + c)).mpr ⟨hchild, hlt⟩
  exact le_of_not_gt hlt

private theorem product_factor_budget_covers_parent_rate (M L : ℝ) :
    M + max 0 (1 / 4 - L) ≤ max 0 M - min 0 L + 1 := by
  have hrate : max 0 (1 / 4 - L) ≤ -min 0 L + 1 := by
    by_cases hL : 0 ≤ L
    · have h0 : 0 ≤ -min 0 L + 1 := by rw [min_eq_left hL]; norm_num
      have h1 : 1 / 4 - L ≤ -min 0 L + 1 := by
        rw [min_eq_left hL]
        nlinarith
      exact max_le_iff.mpr ⟨h0, h1⟩
    · have hL' : L < 0 := lt_of_not_ge hL
      rw [min_eq_right hL'.le, max_eq_right (by linarith)]
      nlinarith
  have hM : M ≤ max 0 M := le_max_right _ _
  have htotal : M + max 0 (1 / 4 - L) ≤ max 0 M + (-min 0 L + 1) :=
    by linarith
  calc
    _ ≤ max 0 M + (-min 0 L + 1) := htotal
    _ = _ := by ring

/- Proof sketch (source 04-calculus.tex:280–313; the same calculation as the polynomial raw
transitions, PacketCalculus/Pending/PolyRawTransitions.lean, with tail factors).
Constants: `G := |T₁.growth (factorRequest … true R) K| + |T₂.growth (factorRequest … false R) K|`,
`η := 1/8`, `need R K := 2 * (G + 1) / η` (invariant by `growth_raiseSideWeight`,
`FactorSpec.raiseSideWeight`). Output truncation at `t` (band `j`, prefix `μ`, budget `M`):
`sourcePrefixTruncation (rawProductTree …) t.sign j μ M` (cutoff `max 0 M + 1`; children of the
product atlas tree by `productAtlas_spec`), so `truncation_terms` holds. At each fiber pair
`q = (α, β)` the factor transitions `TB₁.transition`, `TB₂.transition` at
`⟨t.sign, j, α, factorBudget … true t q⟩`, `⟨t.sign, j, β, factorBudget … false t q⟩` (members of
the factor requests) retain only children of `factorSourceChildren` (`truncation_terms`,
initial segments), whose labels and fringe uses are in the factor requests; so `hG₁`, `hG₂` and
`next_phase_growth_at_margin` (with `B.toUniformPacketBounds`, side weight via `hneed` and the
refinements to `W`) bound their jets by `η Re Z_j + G` on the fringe. Parent jets on the fringe:
expansion = retained weighted children + remainder, so `≤ C exp((η - min 0 lowest) Re Z_j)`
(weights: `transitionWeightJet_family_small_loss`, `weighted_child_jet_norm_le`). Remainder per
pair: `independentJet_product_remainder_bound` (`f g - P Q`), plus the retained pairs `a + c`
outside the output truncation (all `a + c ≥ max 0 M + 1`), each `≤ C exp(-(M + 1 - 2η) Re Z_j)`
(pair expansion: `WeightedSourceExpansionProduct`, `SourcePairJetBounds`); every pair with
`a + c` in the output truncation is retained by both factors (`a < factorBudget`). Sum over the
finite fiber (`ProductEvalSpec` gives the factor domains and the product raw as the fiber sum).
Threshold: the factor thresholds, `B.threshold` and the margin thresholds (all from
`A.threshold` expressions).
Terminal children (last band, `t.band.val + 1 = m`, children `⟨Fin.last m, Fin.snoc α a⟩`):
`TailLabelGrowth` and `next_phase_growth_at_margin` do not reach them; instead their jets are
bounded by a constant. The finite child indices are in the room cuts (`factorTransitionLabels`),
hence in the selected `pairedProductCutLabels T₁ T₂ R`,
so `leafRoomRequestSelected_terminal` (with `T₁.atlas` or `T₂.atlas`, members of the cut list) gives
`ρ > 0` with `(pairedProductLeafDemand … R hR).ordinary.larger ⊆ ball (germPoint b) (2ρ)` and
`closedBall (germPoint b) (3ρ)` inside the coefficient domain. By `hW` (last conjunct of
`Refines`) and `PacketTest.full_ordinary_range`, the ordinary part of every test input lies in
the compact `closedBall (germPoint b) (2ρ)`; on the open set where it lies in the coefficient
domain the leaf raw is its coefficient (`PacketAtlas.terminal_identity`), so the jets are
bounded by `ordinaryCoefficient_jet_bounded` (PacketCalculus/Pending/OrdinaryCoefficientJetBound
.lean:114; the same step as `leaf_bound_step`, Pending/BackgroundLabelBounds.lean:354–421), for
the finitely many words of `W.derivatives` and leaf labels. A constant `M` is `≤ η Re Z_j + M`
on the fringe (`Re Z_j ≥ 0`), so the terminal children enter the same estimate. -/
private theorem factorRequest_sameShape_of_ceiling (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    {R R' : PacketRequest m n k b} (h : R.SameBeforeCeiling R') :
    (factorRequest V₁ V₂ left R).SameGrowthShape (factorRequest V₁ V₂ left R') := by
  cases R; cases R'; cases h; dsimp only at *; subst_vars; exact ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- The transitions of a product of separately prepared tails on a common flag.
At an output transition of budget `M`, the factor
transitions at the fiber prefixes, one budget deeper and lowered by the other factor's
lowest child, give the remainder through `f g - P Q = (f - P) g + P (g - Q)`; the retained
products above the output truncation are paid by the same depth; the growth of the factor
children on the owning fringe is a later growth, paid by the side weight `need`, which
depends only on the request-level growth of the factors; terminal children are bounded on
the ordinary room cut into the factors' coefficient domains.
Source: 04-calculus.tex:157 to 04-calculus.tex:158 and 04-calculus.tex:280 to 04-calculus.tex:313. -/
theorem pairedProductTransitions_backstep (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l) :
    ∃ need : PacketRequest m n k b → ℝ → ℝ,
      (∀ (R : PacketRequest m n k b) (W K : ℝ), need (R.raiseSideWeight W) K = need R K) ∧
      (∀ (R : PacketRequest m n k b) c (hc : R.backstep ≤ c) K,
        need (R.withBackstep c hc) K = need R K) ∧
      (NeedBeforeCeiling need ∧
      ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R)
        {W : PacketRequest m n k b} {ι : Type}
        (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
        (B : DifferentiatedPacketBounds A E)
        (L₁ : ∀ a, TailEvalOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R))
          T₁.atlas (E a))
        (L₂ : ∀ a, TailEvalOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R))
          T₂.atlas (E a))
        (Lp : ∀ a, TailEvalOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) (E a)),
        (∀ a, ProductEvalSpec hN₁ hN₂ (L₁ a) (L₂ a) (Lp a)) →
        ProductFactorTransitionsOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas A E L₁ →
        ProductFactorTransitionsOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas A E L₂ →
        ∀ K : ℝ,
          TailLabelGrowth (factorRequest T₁.atlas T₂.atlas true R)
            (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas A L₁
            (T₁.growth (factorRequest T₁.atlas T₂.atlas true R) K) →
          TailLabelGrowth (factorRequest T₁.atlas T₂.atlas false R)
            (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas A L₂
            (T₂.growth (factorRequest T₁.atlas T₂.atlas false R) K) →
          need R K ≤ R.minimumSideWeight →
          (pairedProductLeafDemand T₁ T₂ hN₁ hN₂ R hR).Refines W →
          ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
            ∃ K' : ℝ, Nonempty (∀ t ∈ (tailRequested p (π + π') R).transitions,
              { tr : TailTransitionOn (tailRequested p (π + π') R)
                  (productAtlas hN₁ hN₂) A E Lp t H K' //
                tr.truncation = sourcePrefixTruncation (productAtlas hN₁ hN₂).tree
                  t.sign t.band t.prefixValues t.budget })) := by
  classical
  let FS := factorSpec hN₁ hN₂
  let need : PacketRequest m n k b → ℝ → ℝ := fun R K =>
    16 * ((|T₁.growth (factorRequest T₁.atlas T₂.atlas true R) K| +
      |T₂.growth (factorRequest T₁.atlas T₂.atlas false R) K|) + 1)
  refine ⟨need, ?_, ?_, ?_, ?_⟩
  · intro R W K
    dsimp [need]
    rw [FS.raiseSideWeight true R W, FS.raiseSideWeight false R W,
      T₁.growth_raiseSideWeight, T₂.growth_raiseSideWeight]
  · intro R c hc K
    have hg₁ := T₁.growth_sameShape (factorRequest T₁.atlas T₂.atlas true (R.withBackstep c hc))
      (factorRequest T₁.atlas T₂.atlas true R) ⟨rfl, rfl, rfl, rfl⟩ K
    have hg₂ := T₂.growth_sameShape (factorRequest T₁.atlas T₂.atlas false (R.withBackstep c hc))
      (factorRequest T₁.atlas T₂.atlas false R) ⟨rfl, rfl, rfl, rfl⟩ K
    simp only [need, hg₁, hg₂]
  · intro R R' h K
    have hg₁ := T₁.growth_sameShape _ _ (factorRequest_sameShape_of_ceiling T₁.atlas T₂.atlas true h) K
    have hg₂ := T₂.growth_sameShape _ _ (factorRequest_sameShape_of_ceiling T₁.atlas T₂.atlas false h) K
    simp only [need, hg₁, hg₂]
  · intro R hR W ι A E B L₁ L₂ Lp hEval hTB₁ hTB₂ K hGrowth₁ hGrowth₂ hside hW
    have hRW : R.Refines W :=
      (tailRequested_refines p (π + π') R).trans
        ((pairedProductLeafDemand_refines_tail T₁ T₂ hN₁ hN₂ R hR).trans hW)
    have hRside : R.minimumSideWeight ≤ W.minimumSideWeight :=
      hRW.2.2.2.2.1
    let G₁ := |T₁.growth (factorRequest T₁.atlas T₂.atlas true R) K|
    let G₂ := |T₂.growth (factorRequest T₁.atlas T₂.atlas false R) K|
    have hmargin₁ : 2 * (G₁ + 1) / (1 / 8 : ℝ) ≤ W.minimumSideWeight := by
      have hneed : 2 * (G₁ + 1) / (1 / 8 : ℝ) ≤ need R K := by
        dsimp [need, G₁, G₂]
        norm_num
        have hnonneg : 0 ≤ |T₂.growth (factorRequest T₁.atlas T₂.atlas false R) K| := abs_nonneg _
        nlinarith
      exact hneed.trans (hside.trans hRside)
    have hmargin₂ : 2 * (G₂ + 1) / (1 / 8 : ℝ) ≤ W.minimumSideWeight := by
      have hneed : 2 * (G₂ + 1) / (1 / 8 : ℝ) ≤ need R K := by
        dsimp [need, G₁, G₂]
        norm_num
        have hnonneg : 0 ≤ |T₁.growth (factorRequest T₁.atlas T₂.atlas true R) K| := abs_nonneg _
        nlinarith
      exact hneed.trans (hside.trans hRside)
    obtain ⟨H₁, hH₁, hchild₁⟩ := product_later_child_norm_bound (B := B) hGrowth₁
      (le_abs_self _) (abs_nonneg _) hmargin₁ (by norm_num)
    obtain ⟨H₂, hH₂, hchild₂⟩ := product_later_child_norm_bound (B := B) hGrowth₂
      (le_abs_self _) (abs_nonneg _) hmargin₂ (by norm_num)
    have hfactorDemand₁ : ∀ sign α,
        (sign, α) ∈ factorCutLabels T₁.atlas T₂.atlas true p π R →
          (sign, α) ∈ pairedProductCutLabels T₁ T₂ R := by
      intro sign α hα
      exact Finset.mem_union.mpr (Or.inl hα)
    have hfactorDemand₂ : ∀ sign α,
        (sign, α) ∈ factorCutLabels T₁.atlas T₂.atlas false p π' R →
          (sign, α) ∈ pairedProductCutLabels T₁ T₂ R := by
      intro sign α hα
      exact Finset.mem_union.mpr (Or.inr hα)
    obtain ⟨Mleaf₁, hMleaf₁, hleaf₁⟩ := product_terminal_factor_bound
      (R := R) (hR := hR) T₁ T₂ hN₁ hN₂ (by simp) L₁ hfactorDemand₁ hW
    obtain ⟨Mleaf₂, hMleaf₂, hleaf₂⟩ := product_terminal_factor_bound
      (R := R) (hR := hR) T₁ T₂ hN₁ hN₂ (by simp) L₂ hfactorDemand₂ hW
    have hfactorRefines₁ :
        (factorRequest T₁.atlas T₂.atlas true R).Refines W :=
      (tailRequested_refines p π (factorRequest T₁.atlas T₂.atlas true R)).trans
        ((T₁.demand_refines (factorRequest T₁.atlas T₂.atlas true R)
          (FS.tail true R hR)).trans
          ((pairedProductLeafDemand_refines_left T₁ T₂ hN₁ hN₂ R hR).trans hW))
    have hfactorRefines₂ :
        (factorRequest T₁.atlas T₂.atlas false R).Refines W :=
      (tailRequested_refines p π' (factorRequest T₁.atlas T₂.atlas false R)).trans
        ((T₂.demand_refines (factorRequest T₁.atlas T₂.atlas false R)
          (FS.tail false R hR)).trans
          ((pairedProductLeafDemand_refines_right T₁ T₂ hN₁ hN₂ R hR).trans hW))
    have hfactorWords₁ := hfactorRefines₁.2.2.1
    have hfactorWords₂ := hfactorRefines₂.2.2.1
    obtain ⟨Bweight, hBweight, hweight⟩ :=
      Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJet_family_small_loss
        B (1 / 8 : ℝ) (by norm_num)
    obtain ⟨BweightPair, hBweightPair, hweightPair⟩ :=
      Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJet_family_small_loss
        B (1 / 4 : ℝ) (by norm_num)
    let Hweight := Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold A (1 / 8 : ℝ)
    let HweightPair := Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold A (1 / 4 : ℝ)
    obtain ⟨HC₁, expr₁, cov₁⟩ := hTB₁.coverage
    obtain ⟨HC₂, expr₂, cov₂⟩ := hTB₂.coverage
    let Hlists : List (List (RateExpression m × ℝ)) :=
      [B.toUniformPacketBounds.threshold.comparisons, hTB₁.transitionThreshold.comparisons,
        hTB₂.transitionThreshold.comparisons, H₁.comparisons, H₂.comparisons,
        Hweight.comparisons, HweightPair.comparisons, HC₁.comparisons, HC₂.comparisons]
    let Hbase : RateThreshold m :=
      ⟨Hlists.flatten⟩
    have hHbase : ∀ e ∈ Hbase.comparisons,
        ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
      intro e he
      obtain ⟨l, hl, he⟩ := List.mem_flatten.mp he
      simp only [Hlists, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact B.toUniformPacketBounds.threshold_expressions e he
      · exact hTB₁.transitionThreshold_expressions e he
      · exact hTB₂.transitionThreshold_expressions e he
      · exact hH₁ e he
      · exact hH₂ e he
      · exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold_expressions
          A (1 / 8 : ℝ) e he
      · exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold_expressions
          A (1 / 4 : ℝ) e he
      · exact expr₁ e he
      · exact expr₂ e he
    have covers₁ (i : ι) (z : ℂ) (hf : (A.test i).workingAnchor - R.backstep ≤ z.re)
        (hr : Hbase.Ready (A.test i).path z.re) : FactorReadsAt (L₁ i) z :=
      fun sg label => cov₁ i sg label z
        ⟨hf, fun e he => hr e (List.mem_flatten.mpr ⟨HC₁.comparisons, by simp [Hlists], he⟩)⟩
    have covers₂ (i : ι) (z : ℂ) (hf : (A.test i).workingAnchor - R.backstep ≤ z.re)
        (hr : Hbase.Ready (A.test i).path z.re) : FactorReadsAt (L₂ i) z :=
      fun sg label => cov₂ i sg label z
        ⟨hf, fun e he => hr e (List.mem_flatten.mpr ⟨HC₂.comparisons, by simp [Hlists], he⟩)⟩
    have hReadyB : ∀ i u, Hbase.Ready (A.test i).path u →
        B.toUniformPacketBounds.threshold.Ready (A.test i).path u := by
      intro i u h e he
      exact h e (List.mem_flatten.mpr ⟨B.toUniformPacketBounds.threshold.comparisons,
        by simp [Hlists], he⟩)
    have hReadyTr₁ : ∀ i u, Hbase.Ready (A.test i).path u →
        hTB₁.transitionThreshold.Ready (A.test i).path u := by
      intro i u h e he
      exact h e (List.mem_flatten.mpr ⟨hTB₁.transitionThreshold.comparisons,
        by simp [Hlists], he⟩)
    have hReadyTr₂ : ∀ i u, Hbase.Ready (A.test i).path u →
        hTB₂.transitionThreshold.Ready (A.test i).path u := by
      intro i u h e he
      exact h e (List.mem_flatten.mpr ⟨hTB₂.transitionThreshold.comparisons,
        by simp [Hlists], he⟩)
    have hReadyLater₁ : ∀ i u, Hbase.Ready (A.test i).path u → H₁.Ready (A.test i).path u := by
      intro i u h e he
      exact h e (List.mem_flatten.mpr ⟨H₁.comparisons, by simp [Hlists], he⟩)
    have hReadyLater₂ : ∀ i u, Hbase.Ready (A.test i).path u → H₂.Ready (A.test i).path u := by
      intro i u h e he
      exact h e (List.mem_flatten.mpr ⟨H₂.comparisons, by simp [Hlists], he⟩)
    have hReadyWeight : ∀ i u, Hbase.Ready (A.test i).path u → Hweight.Ready (A.test i).path u := by
      intro i u h e he
      exact h e (List.mem_flatten.mpr ⟨Hweight.comparisons, by simp [Hlists], he⟩)
    have hReadyWeightPair : ∀ i u, Hbase.Ready (A.test i).path u →
        HweightPair.Ready (A.test i).path u := by
      intro i u h e he
      exact h e (List.mem_flatten.mpr ⟨HweightPair.comparisons, by simp [Hlists], he⟩)
    have hChildPoint₁ :
        ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
          (q : Space t.band.val × Space t.band.val)
          (hq : q ∈ prodFiber T₁.atlas T₂.atlas t.sign t.band.castSucc t.prefixValues)
          (a : ℝ) (ha : a ∈ (hTB₁.transition
            (productFactorTransitionRequest T₁ T₂ true t q)
            (productFactorTransitionRequest_mem T₁ T₂ (R := R) true ht hq)).truncation.terms)
          (word : List (ComplexDerivativeSlot (n + k))),
          word ∈ (factorRequest T₁.atlas T₂.atlas true R).derivatives →
          ∀ i z, z ∈ ((A.test i).geometry.room t.sign t.band).fringe →
          B.toUniformPacketBounds.threshold.Ready (A.test i).path z.re →
          (A.test i).workingAnchor - R.backstep < z.re →
          Hbase.Ready (A.test i).path z.re →
          ‖((L₁ i).raw t.sign (PacketLabel.child t.band q.1 a)).jet word z‖ ≤
            Real.exp (1 / 8 * (((A.test i).geometry.determination t.sign t.band).scale t.band z).re +
              max G₁ Mleaf₁) := by
      intro t ht q hq a ha word hword i z hz hB hf hH
      let tq := productFactorTransitionRequest T₁ T₂ true t q
      have htq := productFactorTransitionRequest_mem T₁ T₂ (R := R) true ht hq
      let tr := hTB₁.transition tq htq
      exact productFactorTransitionChild_uniform_bound T₁ T₂ (R := R) (W := W)
        (A := A) (E := E) (B := B) true L₁ (1 / 8) G₁ Mleaf₁ H₁ hchild₁
        (by norm_num) (abs_nonneg _) hMleaf₁ hleaf₁ hfactorWords₁ ht hq tr ha
        word hword i z hz (covers₁ i z hf.le hH) hB ⟨hf, hReadyLater₁ i z.re hH⟩
    have hChildPoint₂ :
        ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
          (q : Space t.band.val × Space t.band.val)
          (hq : q ∈ prodFiber T₁.atlas T₂.atlas t.sign t.band.castSucc t.prefixValues)
          (a : ℝ) (ha : a ∈ (hTB₂.transition
            (productFactorTransitionRequest T₁ T₂ false t q)
            (productFactorTransitionRequest_mem T₁ T₂ (R := R) false ht hq)).truncation.terms)
          (word : List (ComplexDerivativeSlot (n + k))),
          word ∈ (factorRequest T₁.atlas T₂.atlas false R).derivatives →
          ∀ i z, z ∈ ((A.test i).geometry.room t.sign t.band).fringe →
          B.toUniformPacketBounds.threshold.Ready (A.test i).path z.re →
          (A.test i).workingAnchor - R.backstep < z.re →
          Hbase.Ready (A.test i).path z.re →
          ‖((L₂ i).raw t.sign (PacketLabel.child t.band q.2 a)).jet word z‖ ≤
            Real.exp (1 / 8 * (((A.test i).geometry.determination t.sign t.band).scale t.band z).re +
              max G₂ Mleaf₂) := by
      intro t ht q hq a ha word hword i z hz hB hf hH
      let tq := productFactorTransitionRequest T₁ T₂ false t q
      have htq := productFactorTransitionRequest_mem T₁ T₂ (R := R) false ht hq
      let tr := hTB₂.transition tq htq
      exact productFactorTransitionChild_uniform_bound T₁ T₂ (R := R) (W := W)
        (A := A) (E := E) (B := B) false L₂ (1 / 8) G₂ Mleaf₂ H₂ hchild₂
        (by norm_num) (abs_nonneg _) hMleaf₂ hleaf₂ hfactorWords₂ ht hq tr ha
        word hword i z hz (covers₂ i z hf.le hH) hB ⟨hf, hReadyLater₂ i z.re hH⟩
    let KlocalValid : ∀ (t : TransitionRequest m), t ∈ R.transitions →
        List (ComplexDerivativeSlot (n + k)) → {K : ℝ // 0 ≤ K} := fun t ht word => by
      classical
      let τ := sourcePrefixTruncation (productAtlas hN₁ hN₂).tree
        t.sign t.band t.prefixValues t.budget
      let ParentIndex := RawProductIndex T₁.atlas.coefficientFamily
        T₂.atlas.coefficientFamily t.sign t.band.castSucc t.prefixValues
      let tr₁ : ∀ q : ParentIndex, _ := fun q =>
        hTB₁.transition (productFactorTransitionRequest T₁ T₂ true t q.val)
          (productFactorTransitionRequest_mem T₁ T₂ (R := R) true ht q.property)
      let tr₂ : ∀ q : ParentIndex, _ := fun q =>
        hTB₂.transition (productFactorTransitionRequest T₁ T₂ false t q.val)
          (productFactorTransitionRequest_mem T₁ T₂ (R := R) false ht q.property)
      let leftParentK (q : ParentIndex) :=
        ∑ u ∈ word.sublists.toFinset,
          (max 0 hTB₁.transitionConstant + ∑ a : (tr₁ q).truncation.terms,
            (2 : ℝ) ^ u.length *
              ((wordSplits u).map fun qp =>
                Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band
                  qp.1 a.val Bweight (((m : ℝ) + 1) * Real.exp 1)).sum *
                Real.exp (max G₁ Mleaf₁))
      let rightParentK (q : ParentIndex) :=
        ∑ u ∈ word.sublists.toFinset,
          (max 0 hTB₂.transitionConstant + ∑ a : (tr₂ q).truncation.terms,
            (2 : ℝ) ^ u.length *
              ((wordSplits u).map fun qp =>
                Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band
                  qp.1 a.val Bweight (((m : ℝ) + 1) * Real.exp 1)).sum *
                Real.exp (max G₂ Mleaf₂))
      let factorWeightSum (c : ℝ) :=
        ∑ v ∈ W.derivatives,
          Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band
            v c BweightPair (((m : ℝ) + 1) * Real.exp 1)
      let pairConstant (c : ℝ) :=
        (2 : ℝ) ^ word.length * factorWeightSum c *
          ((2 : ℝ) ^ word.length * Real.exp (max G₁ Mleaf₁ + max G₂ Mleaf₂))
      let splitConstant :=
        ∑ q : ParentIndex,
          (2 : ℝ) ^ word.length *
            (max 0 hTB₁.transitionConstant * rightParentK q +
              (leftParentK q + max 0 hTB₁.transitionConstant) *
                max 0 hTB₂.transitionConstant)
      let omittedConstant :=
        ∑ q : ParentIndex,
          ∑ a ∈ (tr₁ q).truncation.terms,
            ∑ c ∈ (tr₂ q).truncation.terms,
              if a + c ∈ τ.terms then 0 else pairConstant (a + c)
      have hfactorWeightSum_nonneg (c : ℝ) : 0 ≤ factorWeightSum c := by
        apply Finset.sum_nonneg
        intro v hv
        exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg _ _ _ _ _ _
      have hleftParentK_nonneg (q : ParentIndex) : 0 ≤ leftParentK q := by
        dsimp [leftParentK]
        apply Finset.sum_nonneg
        intro u hu
        apply add_nonneg (le_max_left _ _)
        apply Finset.sum_nonneg
        intro a ha
        apply mul_nonneg (mul_nonneg (by positivity) ?_) (Real.exp_nonneg _)
        apply List.sum_nonneg
        intro qp hqp
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hqp
        exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg _ _ _ _ _ _
      have hrightParentK_nonneg (q : ParentIndex) : 0 ≤ rightParentK q := by
        dsimp [rightParentK]
        apply Finset.sum_nonneg
        intro u hu
        apply add_nonneg (le_max_left _ _)
        apply Finset.sum_nonneg
        intro a ha
        apply mul_nonneg (mul_nonneg (by positivity) ?_) (Real.exp_nonneg _)
        apply List.sum_nonneg
        intro qp hqp
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hqp
        exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg _ _ _ _ _ _
      have hpairConstant_nonneg (c : ℝ) : 0 ≤ pairConstant c := by
        dsimp [pairConstant]
        exact mul_nonneg (mul_nonneg (by positivity) (hfactorWeightSum_nonneg c))
          (mul_nonneg (by positivity) (Real.exp_nonneg _))
      have hsplit : 0 ≤ splitConstant := by
        dsimp [splitConstant]
        apply Finset.sum_nonneg
        intro q hq
        apply mul_nonneg (by positivity)
        apply add_nonneg
        · exact mul_nonneg (le_max_left _ _) (hrightParentK_nonneg q)
        · exact mul_nonneg
            (add_nonneg (hleftParentK_nonneg q) (le_max_left _ _))
            (le_max_left _ _)
      have homitted : 0 ≤ omittedConstant := by
        dsimp [omittedConstant]
        apply Finset.sum_nonneg
        intro q hq
        apply Finset.sum_nonneg
        intro a ha
        apply Finset.sum_nonneg
        intro c hc
        split_ifs
        · positivity
        · exact hpairConstant_nonneg (a + c)
      exact ⟨splitConstant + omittedConstant, add_nonneg hsplit homitted⟩
    let Klocal : TransitionRequest m → List (ComplexDerivativeSlot (n + k)) → ℝ :=
      fun t word =>
        if ht : t ∈ R.transitions then (KlocalValid t ht word).val else 0
    let Ktransition (t : TransitionRequest m) :=
      ∑ word ∈ W.derivatives, Klocal t word
    let Ktotal := ∑ t ∈ R.transitions.toFinset, Ktransition t
    have hKlocalValid_nonneg (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (word : List (ComplexDerivativeSlot (n + k))) : 0 ≤ (KlocalValid t ht word).val :=
      (KlocalValid t ht word).property
    have hKlocal_nonneg (t : TransitionRequest m) (word : List (ComplexDerivativeSlot (n + k))) :
        0 ≤ Klocal t word := by
      by_cases ht : t ∈ R.transitions
      · simp [Klocal, ht]
        exact hKlocalValid_nonneg t ht word
      · simp [Klocal, ht]
    have hKtransition_nonneg (t : TransitionRequest m) : 0 ≤ Ktransition t := by
      dsimp [Ktransition]
      apply Finset.sum_nonneg
      intro word hword
      exact hKlocal_nonneg t word
    have hKtotal_nonneg : 0 ≤ Ktotal := by
      dsimp [Ktotal]
      exact Finset.sum_nonneg fun t ht => hKtransition_nonneg t
    refine ⟨Hbase, hHbase, Ktotal, ⟨?_⟩⟩
    intro t htTail
    have ht : t ∈ R.transitions := by
      simpa [tailRequested] using htTail
    let τ := sourcePrefixTruncation (productAtlas hN₁ hN₂).tree
      t.sign t.band t.prefixValues t.budget
    have hτ : τ = sourcePrefixTruncation (productAtlas hN₁ hN₂).tree
        t.sign t.band t.prefixValues t.budget := rfl
    have hTree : (productAtlas hN₁ hN₂).tree =
        rawProductTree T₁.atlas.tree T₂.atlas.tree :=
      (productAtlas_spec hN₁ hN₂).1
    let tr₁ := fun q : RawProductIndex T₁.atlas.coefficientFamily
        T₂.atlas.coefficientFamily t.sign t.band.castSucc t.prefixValues =>
      hTB₁.transition (productFactorTransitionRequest T₁ T₂ true t q.val)
        (productFactorTransitionRequest_mem T₁ T₂ (R := R) true ht q.property)
    let tr₂ := fun q : RawProductIndex T₁.atlas.coefficientFamily
        T₂.atlas.coefficientFamily t.sign t.band.castSucc t.prefixValues =>
      hTB₂.transition (productFactorTransitionRequest T₁ T₂ false t q.val)
        (productFactorTransitionRequest_mem T₁ T₂ (R := R) false ht q.property)
    let admitted (i : ι) :=
      ((A.test i).onTail (tailRequested p (π + π') R) (Lp i).room).admittedRegion
        Hbase t.sign t.band .fringe
    have strict (i : ι) (z : ℂ) (hp : z ∈ admitted i) :
        (A.test i).workingAnchor - R.backstep < z.re :=
      ((A.test i).onTail _ (Lp i).room).cut_lt_re_of_mem_room hp.1.1
    have original (i : ι) (z : ℂ) (hp : z ∈ admitted i) :=
      (A.test i).ownerRegion_onTail_subset (Lp i).room t.sign t.band .fringe hp.1
    let localWitness := fun (i : ι) (z : ℂ)
        (hp : z ∈ admitted i) =>
      Classical.choice (product_transition_local_witness_nonempty T₁ T₂ hN₁ hN₂
        (R := R) hR L₁ L₂ Lp ht τ hτ hTree tr₁ tr₂ (original i z hp) (strict i z hp)
        (hReadyTr₁ i z.re hp.2.2) (hReadyTr₂ i z.re hp.2.2))
    let remainder : ι → List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ :=
      fun i word z => if hp : z ∈ admitted i then
        let w := localWitness i z hp
        complexIndependentJet word (fun x =>
          ((productAtlas hN₁ hN₂).raw t.sign
            ⟨t.band.castSucc, t.prefixValues⟩).value w.parent x -
            ∑ a : τ.terms,
              Complex.exp (-(a.val : ℂ) * Complex.exp
                ((C.logarithm t.sign t.band t.band).value w.rate x)) *
              ((productAtlas hN₁ hN₂).raw t.sign
                (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a) x)
          ((A.test i).input z)
      else 0
    exact ⟨{
      truncation := τ
      truncation_terms := by
        intro a ha
        exact ((τ.exact_terms a).mp ha).2
      remainder := remainder
      local_remainder := by
        intro i z hp
        change z ∈ admitted i at hp
        let w := localWitness i z hp
        refine ⟨w.region, w.parent, w.child, w.rate, w.region_open, w.input_mem,
          w.parent_domain, w.parent_tag, w.child_data, w.rate_domain, w.rate_tag, ?_⟩
        intro word
        dsimp [remainder]
        rw [dif_pos hp]
      estimate := by
        intro i word hword z hp
        change z ∈ admitted i at hp
        have hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe := original i z hp
        have hReady := hp.2.2
        have cover₁ := covers₁ i z hp.2.1 hReady
        have cover₂ := covers₂ i z hp.2.1 hReady
        have hwordR : word ∈ R.derivatives := by
          simpa [tailRequested] using hword
        have hwordW : word ∈ W.derivatives := hRW.2.2.1 hwordR
        have htFin : t ∈ R.transitions.toFinset := List.mem_toFinset.mpr ht
        have hwordFin : word ∈ W.derivatives := hwordW
        have hKword : Klocal t word ≤ Ktransition t := by
          dsimp [Ktransition]
          exact Finset.single_le_sum (fun u _ => hKlocal_nonneg t u) hwordFin
        have hKtransition : Ktransition t ≤ Ktotal := by
          dsimp [Ktotal]
          exact Finset.single_le_sum (fun u _ => hKtransition_nonneg u) htFin
        have hKle : Klocal t word ≤ Ktotal := hKword.trans hKtransition
        have hReadyB' := hReadyB i z.re hReady
        have hReadyTr₁' := hReadyTr₁ i z.re hReady
        have hReadyTr₂' := hReadyTr₂ i z.re hReady
        have hReadyWeight' := hReadyWeight i z.re hReady
        let τ := sourcePrefixTruncation (productAtlas hN₁ hN₂).tree
          t.sign t.band t.prefixValues t.budget
        have hτ : τ = sourcePrefixTruncation (productAtlas hN₁ hN₂).tree
            t.sign t.band t.prefixValues t.budget := rfl
        have hTree : (productAtlas hN₁ hN₂).tree =
            rawProductTree T₁.atlas.tree T₂.atlas.tree :=
          (productAtlas_spec hN₁ hN₂).1
        let w := localWitness i z hp
        have hchildNe : ∀ c : ℝ, PacketLabel.child t.band t.prefixValues c ≠
            (⟨p.castSucc, π + π'⟩ : PacketLabel m) := by
          intro c heq
          have hlevel := congrArg (fun lab : PacketLabel m => lab.1.val) heq
          simp only [PacketLabel.child, Fin.val_mk, Fin.val_castSucc] at hlevel
          have hband := (hR.2 t ht).1
          omega
        have hS : 0 ≤
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re :=
          ((A.test i).geometry.scale_re_positive le_rfl hz.1).le
        let ParentIndex := RawProductIndex T₁.atlas.coefficientFamily
          T₂.atlas.coefficientFamily t.sign t.band.castSucc t.prefixValues
        let Dweight := (((m : ℝ) + 1) * Real.exp 1)
        have hwordFactor₁ : word ∈
            (factorRequest T₁.atlas T₂.atlas true R).derivatives := by
          simpa [factorRequest] using hwordR
        have hwordFactor₂ : word ∈
            (factorRequest T₁.atlas T₂.atlas false R).derivatives := by
          simpa [factorRequest] using hwordR
        let lowerLeft (q : ParentIndex) := childLowerBound T₁.atlas.tree
          t.sign t.band q.val.1
        let lowerRight (q : ParentIndex) := childLowerBound T₂.atlas.tree
          t.sign t.band q.val.2
        let rateLeft (q : ParentIndex) := max 0 (2 * (1 / 8 : ℝ) - lowerLeft q)
        let rateRight (q : ParentIndex) := max 0 (2 * (1 / 8 : ℝ) - lowerRight q)
        have hKtr₁ (q : ParentIndex) : 0 ≤ hTB₁.transitionConstant := by
          by_contra hnot
          have hrem := (tr₁ q).estimate i word
            (by simpa [tailRequested] using hwordFactor₁) z ⟨hp.1, hp.2.1, hReadyTr₁'⟩
          have hrem' : ‖(tr₁ q).remainder i word z‖ ≤
              hTB₁.transitionConstant * Real.exp
                (-(factorBudget T₁.atlas T₂.atlas true t q.val) *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
            simpa [productFactorTransitionRequest] using hrem
          have hexp : 0 < Real.exp
              (-(factorBudget T₁.atlas T₂.atlas true t q.val) *
                (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
            Real.exp_pos _
          have hcoef : hTB₁.transitionConstant * Real.exp
                (-(factorBudget T₁.atlas T₂.atlas true t q.val) *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) < 0 :=
            mul_neg_of_neg_of_pos (lt_of_not_ge hnot) hexp
          have hnorm := norm_nonneg ((tr₁ q).remainder i word z)
          have hcoefNonneg := le_trans hnorm hrem'
          exact (not_le_of_gt hcoef) hcoefNonneg
        have hKtr₂ (q : ParentIndex) : 0 ≤ hTB₂.transitionConstant := by
          by_contra hnot
          have hrem := (tr₂ q).estimate i word
            (by simpa [tailRequested] using hwordFactor₂) z ⟨hp.1, hp.2.1, hReadyTr₂'⟩
          have hrem' : ‖(tr₂ q).remainder i word z‖ ≤
              hTB₂.transitionConstant * Real.exp
                (-(factorBudget T₁.atlas T₂.atlas false t q.val) *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
            simpa [productFactorTransitionRequest] using hrem
          have hexp : 0 < Real.exp
              (-(factorBudget T₁.atlas T₂.atlas false t q.val) *
                (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
            Real.exp_pos _
          have hcoef : hTB₂.transitionConstant * Real.exp
                (-(factorBudget T₁.atlas T₂.atlas false t q.val) *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) < 0 :=
            mul_neg_of_neg_of_pos (lt_of_not_ge hnot) hexp
          have hnorm := norm_nonneg ((tr₂ q).remainder i word z)
          have hcoefNonneg := le_trans hnorm hrem'
          exact (not_le_of_gt hcoef) hcoefNonneg
        let leftParentK (q : ParentIndex) :=
          ∑ u ∈ word.sublists.toFinset,
            (max 0 hTB₁.transitionConstant +
              ∑ a ∈ (tr₁ q).truncation.terms.attach,
              (2 : ℝ) ^ u.length *
                ((wordSplits u).map fun qp =>
                  Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band
                    qp.1 a.val Bweight Dweight).sum * Real.exp (max G₁ Mleaf₁))
        let rightParentK (q : ParentIndex) :=
          ∑ u ∈ word.sublists.toFinset,
            (max 0 hTB₂.transitionConstant +
              ∑ a ∈ (tr₂ q).truncation.terms.attach,
              (2 : ℝ) ^ u.length *
                ((wordSplits u).map fun qp =>
                  Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band
                    qp.1 a.val Bweight Dweight).sum * Real.exp (max G₂ Mleaf₂))
        let leftParentKActual (q : ParentIndex) :=
          ∑ u ∈ word.sublists.toFinset,
            (hTB₁.transitionConstant +
              ∑ a ∈ (tr₁ q).truncation.terms.attach,
                (2 : ℝ) ^ u.length *
                  ((wordSplits u).map fun qp =>
                    Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band
                      qp.1 a.val Bweight Dweight).sum * Real.exp (max G₁ Mleaf₁))
        let rightParentKActual (q : ParentIndex) :=
          ∑ u ∈ word.sublists.toFinset,
            (hTB₂.transitionConstant +
              ∑ a ∈ (tr₂ q).truncation.terms.attach,
                (2 : ℝ) ^ u.length *
                  ((wordSplits u).map fun qp =>
                    Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band
                      qp.1 a.val Bweight Dweight).sum * Real.exp (max G₂ Mleaf₂))
        have hparentLeft (q : ParentIndex) : 0 ≤ leftParentK q ∧
            ∀ u, u.Sublist word →
              ‖((L₁ i).raw t.sign ⟨t.band.castSucc, q.val.1⟩).jet u z‖ ≤
                leftParentK q * Real.exp (rateLeft q *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
          have hpb := product_factor_transition_parent_norm_bound_subwords T₁ T₂ true
            (L := L₁) (t := t) ht q.property (hKtr₁ q)
            (tr₁ q) (1 / 8) (max G₁ Mleaf₁) Bweight Dweight word hwordFactor₁ hz cover₁ (strict i z hp)
            (fun a u hu =>
              hChildPoint₁ t ht q.val q.property a.val a.property u
                (by
                  have huR := R.derivatives_sublist word hwordR u hu
                  simpa [factorRequest] using huR)
                i z hz hReadyB' (strict i z hp) hReady)
            (fun c u hu => by
              have huW := W.derivatives_sublist word hwordW u hu
              have hbelow := (BandRoom.fringe_subset_belowSide _ hz)
              exact hweight i t.sign t.band c u huW z hbelow hReadyB' hReadyWeight')
            hReadyTr₁'
          have hmax : max 0 hTB₁.transitionConstant = hTB₁.transitionConstant :=
            max_eq_right (hKtr₁ q)
          have hactualBound : ∀ u, u.Sublist word →
              ‖((L₁ i).raw t.sign ⟨t.band.castSucc, q.val.1⟩).jet u z‖ ≤
                leftParentKActual q * Real.exp (rateLeft q *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
            simpa [leftParentKActual, lowerLeft, rateLeft, Dweight] using hpb.2
          have hactualLe : leftParentKActual q ≤ leftParentK q := by
            dsimp [leftParentKActual, leftParentK]
            apply Finset.sum_le_sum
            intro u hu
            let S := ∑ a ∈ (tr₁ q).truncation.terms.attach,
              (2 : ℝ) ^ u.length *
                ((wordSplits u).map fun qp =>
                  Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band
                    qp.1 a.val Bweight Dweight).sum * Real.exp (max G₁ Mleaf₁)
            calc
              _ = S + hTB₁.transitionConstant := by ring
              _ ≤ S + max 0 hTB₁.transitionConstant := by
                have h := le_max_right (0 : ℝ) hTB₁.transitionConstant
                nlinarith
              _ = _ := by ring
          refine ⟨hpb.1.trans hactualLe, ?_⟩
          intro u hu
          exact (hactualBound u hu).trans
            (mul_le_mul_of_nonneg_right hactualLe (Real.exp_nonneg _))
        have hparentRight (q : ParentIndex) : 0 ≤ rightParentK q ∧
            ∀ u, u.Sublist word →
              ‖((L₂ i).raw t.sign ⟨t.band.castSucc, q.val.2⟩).jet u z‖ ≤
                rightParentK q * Real.exp (rateRight q *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
          have hpb := product_factor_transition_parent_norm_bound_subwords T₁ T₂ false
            (L := L₂) (t := t) ht q.property (hKtr₂ q)
            (tr₂ q) (1 / 8) (max G₂ Mleaf₂) Bweight Dweight word hwordFactor₂ hz cover₂ (strict i z hp)
            (fun a u hu =>
              hChildPoint₂ t ht q.val q.property a.val a.property u
                (by
                  have huR := R.derivatives_sublist word hwordR u hu
                  simpa [factorRequest] using huR)
                i z hz hReadyB' (strict i z hp) hReady)
            (fun c u hu => by
              have huW := W.derivatives_sublist word hwordW u hu
              have hbelow := (BandRoom.fringe_subset_belowSide _ hz)
              exact hweight i t.sign t.band c u huW z hbelow hReadyB' hReadyWeight')
            hReadyTr₂'
          have hmax : max 0 hTB₂.transitionConstant = hTB₂.transitionConstant :=
            max_eq_right (hKtr₂ q)
          have hactualBound : ∀ u, u.Sublist word →
              ‖((L₂ i).raw t.sign ⟨t.band.castSucc, q.val.2⟩).jet u z‖ ≤
                rightParentKActual q * Real.exp (rateRight q *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
            simpa [rightParentKActual, lowerRight, rateRight, Dweight] using hpb.2
          have hactualLe : rightParentKActual q ≤ rightParentK q := by
            dsimp [rightParentKActual, rightParentK]
            apply Finset.sum_le_sum
            intro u hu
            let S := ∑ a ∈ (tr₂ q).truncation.terms.attach,
              (2 : ℝ) ^ u.length *
                ((wordSplits u).map fun qp =>
                  Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band
                    qp.1 a.val Bweight Dweight).sum * Real.exp (max G₂ Mleaf₂)
            calc
              _ = S + hTB₂.transitionConstant := by ring
              _ ≤ S + max 0 hTB₂.transitionConstant := by
                have h := le_max_right (0 : ℝ) hTB₂.transitionConstant
                nlinarith
              _ = _ := by ring
          refine ⟨hpb.1.trans hactualLe, ?_⟩
          intro u hu
          exact (hactualBound u hu).trans
            (mul_le_mul_of_nonneg_right hactualLe (Real.exp_nonneg _))
        have hFactorWord₁ : ∀ u, u.Sublist word →
            u ∈ (factorRequest T₁.atlas T₂.atlas true R).derivatives := by
          intro u hu
          have huR := R.derivatives_sublist word hwordR u hu
          simpa [factorRequest] using huR
        have hFactorWord₂ : ∀ u, u.Sublist word →
            u ∈ (factorRequest T₁.atlas T₂.atlas false R).derivatives := by
          intro u hu
          have huR := R.derivatives_sublist word hwordR u hu
          simpa [factorRequest] using huR
        let factorPairJet (q : ParentIndex) (a c : ℝ) :=
          ((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band (a + c) qp.1 z *
              ((wordSplits qp.2).map fun vw =>
                ((L₁ i).raw t.sign (PacketLabel.child t.band q.val.1 a)).jet vw.1 z *
                  ((L₂ i).raw t.sign (PacketLabel.child t.band q.val.2 c)).jet vw.2 z).sum).sum
        let factorExpansionL (q : ParentIndex)
            (u : List (ComplexDerivativeSlot (n + k))) :=
          ∑ a : (tr₁ q).truncation.terms,
            ((wordSplits u).map fun qp =>
              transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
                ((L₁ i).raw t.sign (PacketLabel.child t.band q.val.1 a.val)).jet qp.2 z).sum
        let factorExpansionR (q : ParentIndex)
            (u : List (ComplexDerivativeSlot (n + k))) :=
          ∑ c : (tr₂ q).truncation.terms,
            ((wordSplits u).map fun qp =>
              transitionWeightJet (E i) t.sign t.band c.val qp.1 z *
                ((L₂ i).raw t.sign (PacketLabel.child t.band q.val.2 c.val)).jet qp.2 z).sum
        let fullParentConv (q : ParentIndex) :=
          ((wordSplits word).map fun uv =>
            ((L₁ i).raw t.sign ⟨t.band.castSucc, q.val.1⟩).jet uv.1 z *
              ((L₂ i).raw t.sign ⟨t.band.castSucc, q.val.2⟩).jet uv.2 z).sum
        let allPairSum (q : ParentIndex) :=
          ∑ a ∈ (tr₁ q).truncation.terms.attach,
            ∑ c ∈ (tr₂ q).truncation.terms.attach, factorPairJet q a.val c.val
        let retainedFiber (q : ParentIndex) :=
          ∑ a ∈ (tr₁ q).truncation.terms,
            ∑ c ∈ (tr₂ q).truncation.terms,
              if a + c ∈ τ.terms then factorPairJet q a c else 0
        let omittedFiber (q : ParentIndex) :=
          ∑ a ∈ (tr₁ q).truncation.terms,
            ∑ c ∈ (tr₂ q).truncation.terms,
              if a + c ∈ τ.terms then 0 else factorPairJet q a c
        let parentAttach : Finset ParentIndex :=
          (prodFiber T₁.atlas T₂.atlas t.sign t.band.castSucc t.prefixValues).attach
        let retainedPairSum := ∑ q ∈ parentAttach, retainedFiber q
        let omittedPairSum := ∑ q ∈ parentAttach, omittedFiber q
        have hsplitBound (q : ParentIndex) :
            ‖((wordSplits word).map fun uv =>
                ((L₁ i).raw t.sign ⟨t.band.castSucc, q.val.1⟩).jet uv.1 z *
                  ((L₂ i).raw t.sign ⟨t.band.castSucc, q.val.2⟩).jet uv.2 z).sum -
              ∑ a ∈ (tr₁ q).truncation.terms.attach,
                ∑ c ∈ (tr₂ q).truncation.terms.attach, factorPairJet q a.val c.val‖ ≤
              (2 : ℝ) ^ word.length *
                (max 0 hTB₁.transitionConstant * rightParentK q +
                  (leftParentK q + max 0 hTB₁.transitionConstant) *
                    max 0 hTB₂.transitionConstant) *
                Real.exp (-max 0 t.budget *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
          let trL := tr₁ q
          let trR := tr₂ q
          let parentL (u : List (ComplexDerivativeSlot (n + k))) :=
            ((L₁ i).raw t.sign ⟨t.band.castSucc, q.val.1⟩).jet u z
          let parentR (u : List (ComplexDerivativeSlot (n + k))) :=
            ((L₂ i).raw t.sign ⟨t.band.castSucc, q.val.2⟩).jet u z
          let remL (u : List (ComplexDerivativeSlot (n + k))) := trL.remainder i u z
          let remR (u : List (ComplexDerivativeSlot (n + k))) := trR.remainder i u z
          let expandL := factorExpansionL q
          let expandR := factorExpansionR q
          have hbudgetL : max 0 t.budget + rateRight q ≤
                factorBudget T₁.atlas T₂.atlas true t q.val := by
            have hrate : rateRight q = max 0 (1 / 4 - lowerRight q) := by
              norm_num [rateRight]
            rw [hrate]
            simpa [lowerRight, factorBudget] using
              product_factor_budget_covers_parent_rate (max 0 t.budget)
                (childLowerBound T₂.atlas.tree t.sign t.band q.val.2)
          have hbudgetR : max 0 t.budget + rateLeft q ≤
                factorBudget T₁.atlas T₂.atlas false t q.val := by
            have hrate : rateLeft q = max 0 (1 / 4 - lowerLeft q) := by
              norm_num [rateLeft]
            rw [hrate]
            simpa [lowerLeft, factorBudget] using
              product_factor_budget_covers_parent_rate (max 0 t.budget)
                (childLowerBound T₁.atlas.tree t.sign t.band q.val.1)
          have hbudgetLnonneg : 0 ≤ factorBudget T₁.atlas T₂.atlas true t q.val := by
            change 0 ≤ max 0 t.budget - min 0
              (childLowerBound T₂.atlas.tree t.sign t.band q.val.2) + 1
            have hmax : 0 ≤ max 0 t.budget := le_max_left _ _
            have hmin : min 0
                (childLowerBound T₂.atlas.tree t.sign t.band q.val.2) ≤ 0 := min_le_left _ _
            nlinarith
          have hbudgetRnonneg : 0 ≤ factorBudget T₁.atlas T₂.atlas false t q.val := by
            change 0 ≤ max 0 t.budget - min 0
              (childLowerBound T₁.atlas.tree t.sign t.band q.val.1) + 1
            have hmax : 0 ≤ max 0 t.budget := le_max_left _ _
            have hmin : min 0
                (childLowerBound T₁.atlas.tree t.sign t.band q.val.1) ≤ 0 := min_le_left _ _
            nlinarith
          have hRemL (u : List (ComplexDerivativeSlot (n + k))) (hu : u.Sublist word) :
              ‖remL u‖ ≤ hTB₁.transitionConstant *
                Real.exp (-(max 0 t.budget + rateRight q) *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
            have hrem := trL.estimate i u
              (by simpa [tailRequested] using hFactorWord₁ u hu) z ⟨hp.1, hp.2.1, hReadyTr₁'⟩
            have hrem' : ‖trL.remainder i u z‖ ≤ hTB₁.transitionConstant *
                Real.exp (-(factorBudget T₁.atlas T₂.atlas true t q.val) *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
              simpa [trL, productFactorTransitionRequest] using hrem
            have hexp : Real.exp
                (-(factorBudget T₁.atlas T₂.atlas true t q.val) *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) ≤
                Real.exp (-(max 0 t.budget + rateRight q) *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
              apply Real.exp_le_exp.mpr
              have h := mul_le_mul_of_nonneg_right hbudgetL hS
              nlinarith
            calc
              _ ≤ hTB₁.transitionConstant *
                  Real.exp (-(factorBudget T₁.atlas T₂.atlas true t q.val) *
                    (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
                    simpa [remL, trL] using hrem'
              _ ≤ _ := mul_le_mul_of_nonneg_left hexp (hKtr₁ q)
          have hRemR (u : List (ComplexDerivativeSlot (n + k))) (hu : u.Sublist word) :
              ‖remR u‖ ≤ hTB₂.transitionConstant *
                Real.exp (-(max 0 t.budget + rateLeft q) *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
            have hrem := trR.estimate i u
              (by simpa [tailRequested] using hFactorWord₂ u hu) z ⟨hp.1, hp.2.1, hReadyTr₂'⟩
            have hrem' : ‖trR.remainder i u z‖ ≤ hTB₂.transitionConstant *
                Real.exp (-(factorBudget T₁.atlas T₂.atlas false t q.val) *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
              simpa [trR, productFactorTransitionRequest] using hrem
            have hexp : Real.exp
                (-(factorBudget T₁.atlas T₂.atlas false t q.val) *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) ≤
                Real.exp (-(max 0 t.budget + rateLeft q) *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
              apply Real.exp_le_exp.mpr
              have h := mul_le_mul_of_nonneg_right hbudgetR hS
              nlinarith
            calc
              _ ≤ hTB₂.transitionConstant *
                  Real.exp (-(factorBudget T₁.atlas T₂.atlas false t q.val) *
                    (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
                    simpa [remR, trR] using hrem'
              _ ≤ _ := mul_le_mul_of_nonneg_left hexp (hKtr₂ q)
          have hparentR (u : List (ComplexDerivativeSlot (n + k))) (hu : u.Sublist word) :
              ‖parentR u‖ ≤ rightParentK q *
                Real.exp (rateRight q *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
            (hparentRight q).2 u hu
          have hparentL_correct (u : List (ComplexDerivativeSlot (n + k))) (hu : u.Sublist word) :
              ‖parentL u‖ ≤ leftParentK q *
                Real.exp (rateLeft q *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
            (hparentLeft q).2 u hu
          have hPL (u : List (ComplexDerivativeSlot (n + k))) (hu : u.Sublist word) :
              ‖expandL u‖ ≤ (leftParentK q + hTB₁.transitionConstant) *
                Real.exp (rateLeft q *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
            have hwordU := hFactorWord₁ u hu
            have hexpOne : 1 ≤ Real.exp (rateLeft q *
                (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
              Real.one_le_exp_iff.mpr (mul_nonneg (le_max_left _ _) hS)
            have hfactorExpansion := product_factor_transition_parent_expansion
              T₁ T₂ true L₁ ht q.property trL u hwordU hz cover₁ (strict i z hp) hReadyTr₁'
            have hident : expandL u = parentL u - remL u := by
              have hFactorIdentity : parentL u = remL u + expandL u := by
                simpa [parentL, remL, expandL, factorExpansionL, trL] using hfactorExpansion
              rw [hFactorIdentity]
              ring
            rw [hident]
            calc
              _ ≤ ‖parentL u‖ + ‖remL u‖ := norm_sub_le _ _
              _ ≤ leftParentK q * Real.exp (rateLeft q *
                    (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) +
                  hTB₁.transitionConstant := add_le_add (hparentL_correct u hu)
                    (by
                      have hb := hRemL u hu
                      have hexp : Real.exp (-(max 0 t.budget + rateRight q) *
                          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) ≤ 1 := by
                        apply Real.exp_le_one_iff.mpr
                        have hnonneg : 0 ≤ max 0 t.budget + rateRight q :=
                          add_nonneg (le_max_left _ _) (le_max_left _ _)
                        nlinarith [mul_nonneg hnonneg hS]
                      calc
                        _ ≤ hTB₁.transitionConstant *
                            Real.exp (-(max 0 t.budget + rateRight q) *
                              (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := hb
                        _ ≤ hTB₁.transitionConstant * 1 :=
                              mul_le_mul_of_nonneg_left hexp (hKtr₁ q)
                        _ = _ := by ring)
              _ ≤ (leftParentK q + hTB₁.transitionConstant) *
                    Real.exp (rateLeft q *
                      (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
                    calc
                      _ ≤ leftParentK q *
                          Real.exp (rateLeft q *
                            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) +
                            hTB₁.transitionConstant *
                              Real.exp (rateLeft q *
                                (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
                        apply add_le_add (le_refl _)
                        calc
                          _ = hTB₁.transitionConstant * 1 := by ring
                          _ ≤ _ := mul_le_mul_of_nonneg_left hexpOne (hKtr₁ q)
                      _ = _ := by ring
          have hPR (u : List (ComplexDerivativeSlot (n + k))) (hu : u.Sublist word) :
              ‖expandR u‖ ≤ (rightParentK q + hTB₂.transitionConstant) *
                Real.exp (rateRight q *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
            have hwordU := hFactorWord₂ u hu
            have hexpOne : 1 ≤ Real.exp (rateRight q *
                (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
              Real.one_le_exp_iff.mpr (mul_nonneg (le_max_left _ _) hS)
            have hfactorExpansion := product_factor_transition_parent_expansion
              T₁ T₂ false L₂ ht q.property trR u hwordU hz cover₂ (strict i z hp) hReadyTr₂'
            have hident : expandR u = parentR u - remR u := by
              have hFactorIdentity : parentR u = remR u + expandR u := by
                simpa [parentR, remR, expandR, factorExpansionR, trR] using hfactorExpansion
              rw [hFactorIdentity]
              ring
            rw [hident]
            calc
              _ ≤ ‖parentR u‖ + ‖remR u‖ := norm_sub_le _ _
              _ ≤ rightParentK q * Real.exp (rateRight q *
                    (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) +
                  hTB₂.transitionConstant := add_le_add (hparentR u hu)
                    (by
                      have hb := hRemR u hu
                      have hexp : Real.exp (-(max 0 t.budget + rateLeft q) *
                          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) ≤ 1 := by
                        apply Real.exp_le_one_iff.mpr
                        have hnonneg : 0 ≤ max 0 t.budget + rateLeft q :=
                          add_nonneg (le_max_left _ _) (le_max_left _ _)
                        nlinarith [mul_nonneg hnonneg hS]
                      calc
                        _ ≤ hTB₂.transitionConstant *
                            Real.exp (-(max 0 t.budget + rateLeft q) *
                              (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := hb
                        _ ≤ hTB₂.transitionConstant * 1 :=
                              mul_le_mul_of_nonneg_left hexp (hKtr₂ q)
                        _ = _ := by ring)
              _ ≤ (rightParentK q + hTB₂.transitionConstant) *
                    Real.exp (rateRight q *
                      (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
                    calc
                      _ ≤ rightParentK q *
                          Real.exp (rateRight q *
                            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) +
                            hTB₂.transitionConstant *
                              Real.exp (rateRight q *
                                (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
                        apply add_le_add (le_refl _)
                        calc
                          _ = hTB₂.transitionConstant * 1 := by ring
                          _ ≤ _ := mul_le_mul_of_nonneg_left hexpOne (hKtr₂ q)
                      _ = _ := by ring
          have hExpL (u : List (ComplexDerivativeSlot (n + k))) (hu : u.Sublist word) :
              parentL u = remL u + expandL u := by
            have hFactor := product_factor_transition_parent_expansion T₁ T₂ true L₁
              ht q.property trL u (hFactorWord₁ u hu) hz cover₁ (strict i z hp) hReadyTr₁'
            simpa [parentL, remL, expandL, factorExpansionL, trL] using hFactor
          have hExpR (u : List (ComplexDerivativeSlot (n + k))) (hu : u.Sublist word) :
              parentR u = remR u + expandR u := by
            have hFactor := product_factor_transition_parent_expansion T₁ T₂ false L₂
              ht q.property trR u (hFactorWord₂ u hu) hz cover₂ (strict i z hp) hReadyTr₂'
            simpa [parentR, remR, expandR, factorExpansionR, trR] using hFactor
          have hF₁ : ∀ uv ∈ wordSplits word,
              parentL uv.1 = remL uv.1 + expandL uv.1 := by
            intro uv huv
            exact hExpL uv.1 (Hilbert16.PacketCalculus.wordSplits_sublist word uv huv).1
          have hF₂ : ∀ uv ∈ wordSplits word,
              parentR uv.2 = remR uv.2 + expandR uv.2 := by
            intro uv huv
            exact hExpR uv.2 (Hilbert16.PacketCalculus.wordSplits_sublist word uv huv).2
          have hRem₁ : ∀ uv ∈ wordSplits word,
              ‖remL uv.1‖ ≤ hTB₁.transitionConstant *
                Real.exp (-(max 0 t.budget + rateRight q) *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
            intro uv huv
            exact hRemL uv.1
              (Hilbert16.PacketCalculus.wordSplits_sublist word uv huv).1
          have hRem₂ : ∀ uv ∈ wordSplits word,
              ‖remR uv.2‖ ≤ hTB₂.transitionConstant *
                Real.exp (-(max 0 t.budget + rateLeft q) *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
            intro uv huv
            exact hRemR uv.2
              (Hilbert16.PacketCalculus.wordSplits_sublist word uv huv).2
          have hF₂bound : ∀ uv ∈ wordSplits word,
              ‖parentR uv.2‖ ≤ rightParentK q *
                Real.exp (rateRight q *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
            intro uv huv
            exact hparentR uv.2
              (Hilbert16.PacketCalculus.wordSplits_sublist word uv huv).2
          have hP₁bound : ∀ uv ∈ wordSplits word,
              ‖expandL uv.1‖ ≤ (leftParentK q + hTB₁.transitionConstant) *
                Real.exp (rateLeft q *
                  (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
            intro uv huv
            exact hPL uv.1
              (Hilbert16.PacketCalculus.wordSplits_sublist word uv huv).1
          have hfiniteWeighted :=
            productTransition_finite_weighted_expansion_product (E i) t.sign t.band
              trL.truncation.terms trR.truncation.terms
              (fun a u => ((L₁ i).raw t.sign
                (PacketLabel.child t.band q.val.1 a.val)).jet u z)
              (fun c u => ((L₂ i).raw t.sign
                (PacketLabel.child t.band q.val.2 c.val)).jet u z)
              word z hz.1
          have hfiniteWeighted' :
              ((wordSplits word).map fun uv => expandL uv.1 * expandR uv.2).sum =
                ∑ a ∈ trL.truncation.terms.attach,
                  ∑ c ∈ trR.truncation.terms.attach, factorPairJet q a.val c.val := by
            simpa [expandL, expandR, factorExpansionL, factorExpansionR,
              trL, trR, factorPairJet, Finset.univ_eq_attach] using hfiniteWeighted
          have hKp₁_nonneg : 0 ≤ leftParentK q + hTB₁.transitionConstant :=
            add_nonneg (hparentLeft q).1 (hKtr₁ q)
          have hsplitQ := product_transition_split_remainder_bound word
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re
            (max 0 t.budget) (rateLeft q) (rateRight q)
            hTB₁.transitionConstant (rightParentK q)
            (leftParentK q + hTB₁.transitionConstant) hTB₂.transitionConstant
            parentL parentR remL remR expandL expandR hF₁ hF₂ hRem₁ hF₂bound hP₁bound hRem₂
            (hKtr₁ q) (hparentRight q).1 hKp₁_nonneg (hKtr₂ q)
          rw [hfiniteWeighted'] at hsplitQ
          simpa [fullParentConv, allPairSum, parentL, parentR,
            max_eq_right (hKtr₁ q), max_eq_right (hKtr₂ q)] using hsplitQ
        let factorWeightSumOuter (c : ℝ) :=
          ∑ v ∈ W.derivatives,
            Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band
              v c BweightPair (((m : ℝ) + 1) * Real.exp 1)
        let pairConstantOuter (c : ℝ) :=
          (2 : ℝ) ^ word.length * factorWeightSumOuter c *
            ((2 : ℝ) ^ word.length * Real.exp (max G₁ Mleaf₁ + max G₂ Mleaf₂))
        have hfactorWeightSumOuter_nonneg (c : ℝ) : 0 ≤ factorWeightSumOuter c := by
          apply Finset.sum_nonneg
          intro v hv
          exact Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg _ _ _ _ _ _
        have hpairJetBound (q : ParentIndex) (a c : ℝ)
            (ha : a ∈ (tr₁ q).truncation.terms)
            (hc : c ∈ (tr₂ q).truncation.terms)
            (hnot : a + c ∉ τ.terms) :
            ‖factorPairJet q a c‖ ≤ pairConstantOuter (a + c) *
              Real.exp (-max 0 t.budget *
                (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
          have hgap := product_transition_omitted_pair_gap T₁ T₂ hN₁ hN₂
            (R := R) ht (τ := τ) hτ hTree tr₁ tr₂ q ha hc hnot
          have hmargin : max 0 t.budget + 2 * (1 / 4 : ℝ) ≤ a + c := by
            have hcut : t.budget ≤ max 0 t.budget := le_max_right _ _
            nlinarith
          have hweightBound : ∀ uv ∈ wordSplits word,
              ‖transitionWeightJet (E i) t.sign t.band (a + c) uv.1 z‖ ≤
                factorWeightSumOuter (a + c) *
                  Real.exp (-((a + c) - 1 / 4) *
                    (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
            intro uv huv
            have hsplit := Hilbert16.PacketCalculus.wordSplits_sublist word uv huv
            have hwordSub := W.derivatives_sublist word hwordW uv.1 hsplit.1
            have hsingle :
                Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band
                  uv.1 (a + c) BweightPair (((m : ℝ) + 1) * Real.exp 1) ≤
                  factorWeightSumOuter (a + c) := by
              dsimp [factorWeightSumOuter]
              exact Finset.single_le_sum
                (fun x hx =>
                  Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg
                    F t.band x (a + c) BweightPair Dweight) hwordSub
            have hwt := hweightPair i t.sign t.band (a + c) uv.1 hwordSub z
              (BandRoom.fringe_subset_belowSide _ hz) hReadyB' (hReadyWeightPair i z.re hReady)
            exact hwt.trans (mul_le_mul_of_nonneg_right hsingle (Real.exp_nonneg _))
          have hleft (u : List (ComplexDerivativeSlot (n + k))) (hu : u.Sublist word) :
              ‖((L₁ i).raw t.sign (PacketLabel.child t.band q.val.1 a)).jet u z‖ ≤
                Real.exp (1 / 8 * (((A.test i).geometry.determination t.sign t.band).scale
                  t.band z).re + max G₁ Mleaf₁) :=
            hChildPoint₁ t ht q.val q.property a ha u (hFactorWord₁ u hu)
              i z hz hReadyB' (strict i z hp) hReady
          have hright (u : List (ComplexDerivativeSlot (n + k))) (hu : u.Sublist word) :
              ‖((L₂ i).raw t.sign (PacketLabel.child t.band q.val.2 c)).jet u z‖ ≤
                Real.exp (1 / 8 * (((A.test i).geometry.determination t.sign t.band).scale
                  t.band z).re + max G₂ Mleaf₂) :=
            hChildPoint₂ t ht q.val q.property c hc u (hFactorWord₂ u hu)
              i z hz hReadyB' (strict i z hp) hReady
          have hpair := product_transition_weighted_pair_jet_norm_le (E i)
            t.sign t.band a c
            (fun u => ((L₁ i).raw t.sign (PacketLabel.child t.band q.val.1 a)).jet u z)
            (fun u => ((L₂ i).raw t.sign (PacketLabel.child t.band q.val.2 c)).jet u z)
            word z hS (hfactorWeightSumOuter_nonneg (a + c)) hmargin
            hweightBound hleft hright
          simpa [pairConstantOuter, factorPairJet] using hpair
        let splitCoefficient :=
          ∑ q ∈ parentAttach,
            (2 : ℝ) ^ word.length *
              (max 0 hTB₁.transitionConstant * rightParentK q +
                (leftParentK q + max 0 hTB₁.transitionConstant) *
                  max 0 hTB₂.transitionConstant)
        let omittedCoefficient :=
          ∑ q ∈ parentAttach,
            ∑ a ∈ (tr₁ q).truncation.terms,
              ∑ c ∈ (tr₂ q).truncation.terms,
                if a + c ∈ τ.terms then 0 else pairConstantOuter (a + c)
        let decay := Real.exp (-max 0 t.budget *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)
        have hsplitAggregate :
            ‖(∑ q ∈ parentAttach, fullParentConv q) -
              ∑ q ∈ parentAttach, allPairSum q‖ ≤ splitCoefficient * decay := by
          have hsumSub :
              (∑ q ∈ parentAttach, fullParentConv q) -
                ∑ q ∈ parentAttach, allPairSum q =
              ∑ q ∈ parentAttach, (fullParentConv q - allPairSum q) := by
            rw [← Finset.sum_sub_distrib]
          rw [hsumSub]
          calc
            _ ≤ ∑ q ∈ parentAttach, ‖fullParentConv q - allPairSum q‖ := norm_sum_le _ _
            _ ≤ ∑ q ∈ parentAttach,
                  ((2 : ℝ) ^ word.length *
                    (max 0 hTB₁.transitionConstant * rightParentK q +
                      (leftParentK q + max 0 hTB₁.transitionConstant) *
                        max 0 hTB₂.transitionConstant)) * decay := by
                    apply Finset.sum_le_sum
                    intro q hq
                    simpa [fullParentConv, allPairSum, max_eq_right (hKtr₁ q),
                      max_eq_right (hKtr₂ q), decay] using hsplitBound q
            _ = splitCoefficient * decay := by
                  dsimp [splitCoefficient]
                  rw [← Finset.sum_mul]
        have hpairDropped (q : ParentIndex) (a c : ℝ)
            (ha : a ∈ (tr₁ q).truncation.terms)
            (hc : c ∈ (tr₂ q).truncation.terms) :
            ‖if a + c ∈ τ.terms then 0 else factorPairJet q a c‖ ≤
              (if a + c ∈ τ.terms then 0 else pairConstantOuter (a + c) * decay) := by
          by_cases hkeep : a + c ∈ τ.terms
          · simp [hkeep]
          · have hbound := hpairJetBound q a c ha hc hkeep
            simp [hkeep, decay] at hbound ⊢
            exact hbound
        have hOmittedFiber (q : ParentIndex) :
            ‖∑ a ∈ (tr₁ q).truncation.terms,
                ∑ c ∈ (tr₂ q).truncation.terms,
                  if a + c ∈ τ.terms then 0 else factorPairJet q a c‖ ≤
              (∑ a ∈ (tr₁ q).truncation.terms,
                ∑ c ∈ (tr₂ q).truncation.terms,
                  if a + c ∈ τ.terms then 0 else pairConstantOuter (a + c)) * decay := by
          calc
            _ ≤ ∑ a ∈ (tr₁ q).truncation.terms,
                  ‖∑ c ∈ (tr₂ q).truncation.terms,
                    if a + c ∈ τ.terms then 0 else factorPairJet q a c‖ := norm_sum_le _ _
            _ ≤ ∑ a ∈ (tr₁ q).truncation.terms,
                  ∑ c ∈ (tr₂ q).truncation.terms,
                    ‖if a + c ∈ τ.terms then 0 else factorPairJet q a c‖ := by
                    apply Finset.sum_le_sum
                    intro a ha
                    exact norm_sum_le _ _
            _ ≤ ∑ a ∈ (tr₁ q).truncation.terms,
                  ∑ c ∈ (tr₂ q).truncation.terms,
                    if a + c ∈ τ.terms then 0 else pairConstantOuter (a + c) * decay := by
                    apply Finset.sum_le_sum
                    intro a ha
                    apply Finset.sum_le_sum
                    intro c hc
                    exact hpairDropped q a c ha hc
            _ = ∑ a ∈ (tr₁ q).truncation.terms,
                  ((∑ c ∈ (tr₂ q).truncation.terms,
                    if a + c ∈ τ.terms then 0 else pairConstantOuter (a + c)) * decay) := by
                    apply Finset.sum_congr rfl
                    intro a ha
                    have hinner :
                        (∑ c ∈ (tr₂ q).truncation.terms,
                          if a + c ∈ τ.terms then 0 else pairConstantOuter (a + c) * decay) =
                          (∑ c ∈ (tr₂ q).truncation.terms,
                            if a + c ∈ τ.terms then 0 else pairConstantOuter (a + c)) * decay := by
                      calc
                        _ = ∑ c ∈ (tr₂ q).truncation.terms,
                            (if a + c ∈ τ.terms then 0 else pairConstantOuter (a + c)) * decay := by
                              apply Finset.sum_congr rfl
                              intro c hc
                              split_ifs <;> simp
                        _ = _ := by rw [← Finset.sum_mul]
                    exact hinner
            _ = (∑ a ∈ (tr₁ q).truncation.terms,
                  ∑ c ∈ (tr₂ q).truncation.terms,
                    if a + c ∈ τ.terms then 0 else pairConstantOuter (a + c)) * decay := by
                    rw [← Finset.sum_mul]
        have hOmittedAggregate : ‖∑ q ∈ parentAttach,
              ∑ a ∈ (tr₁ q).truncation.terms,
                ∑ c ∈ (tr₂ q).truncation.terms,
                  if a + c ∈ τ.terms then 0 else factorPairJet q a c‖ ≤
            omittedCoefficient * decay := by
          calc
            _ ≤ ∑ q ∈ parentAttach,
                  ‖∑ a ∈ (tr₁ q).truncation.terms,
                    ∑ c ∈ (tr₂ q).truncation.terms,
                      if a + c ∈ τ.terms then 0 else factorPairJet q a c‖ := norm_sum_le _ _
            _ ≤ ∑ q ∈ parentAttach,
                  (∑ a ∈ (tr₁ q).truncation.terms,
                    ∑ c ∈ (tr₂ q).truncation.terms,
                      if a + c ∈ τ.terms then 0 else pairConstantOuter (a + c)) * decay :=
                  Finset.sum_le_sum fun q _ => hOmittedFiber q
            _ = omittedCoefficient * decay := by
                  dsimp [omittedCoefficient]
                  rw [← Finset.sum_mul]
        have hAllPairPlain (q : ParentIndex) :
            allPairSum q =
              ∑ a ∈ (tr₁ q).truncation.terms,
                ∑ c ∈ (tr₂ q).truncation.terms, factorPairJet q a c := by
          dsimp [allPairSum]
          calc
            _ = ∑ a ∈ (tr₁ q).truncation.terms.attach,
                  ∑ c ∈ (tr₂ q).truncation.terms,
                    factorPairJet q a.1 c := by
                      apply Finset.sum_congr rfl
                      intro a ha
                      exact productTransition_attach_sum (tr₂ q).truncation.terms
                        (fun c => factorPairJet q a.1 c)
            _ = _ := productTransition_attach_sum (tr₁ q).truncation.terms
              (fun a => ∑ c ∈ (tr₂ q).truncation.terms, factorPairJet q a c)
        have hOnePairSplit (q : ParentIndex) :
            allPairSum q = retainedFiber q + omittedFiber q := by
          rw [hAllPairPlain q]
          dsimp [retainedFiber, omittedFiber]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro a ha
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro c hc
          by_cases hkeep : a + c ∈ τ.terms <;> simp [hkeep]
        have hAllPairSplit :
            (∑ q ∈ parentAttach, allPairSum q) = retainedPairSum + omittedPairSum := by
          calc
            _ = ∑ q ∈ parentAttach, (retainedFiber q + omittedFiber q) := by
              apply Finset.sum_congr rfl
              intro q hq
              exact hOnePairSplit q
            _ = _ := Finset.sum_add_distrib
        let parentConvSum := ∑ q ∈ parentAttach, fullParentConv q
        let childWeightedSum :=
          ∑ a ∈ τ.terms.attach,
            ((wordSplits word).map fun qp =>
              transitionWeightJet (E i) t.sign t.band a.val qp.1 z *
                complexIndependentJet qp.2
                  (((productAtlas hN₁ hN₂).raw t.sign
                    (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a))
                  ((A.test i).input z)).sum
        have hchildRegroup := product_transition_output_child_terms_regroup
          T₁ T₂ hN₁ hN₂ L₁ L₂ Lp hEval ht hτ hTree hz cover₁ cover₂ w tr₁ tr₂ hchildNe word
        have hchildTerms : childWeightedSum = retainedPairSum := by
          change
            (∑ c ∈ τ.terms.attach,
              ((wordSplits word).map fun qp =>
                transitionWeightJet (E i) t.sign t.band c.val qp.1 z *
                  complexIndependentJet qp.2
                    (((productAtlas hN₁ hN₂).raw t.sign
                      (PacketLabel.child t.band t.prefixValues c.val)).value (w.child c))
                    ((A.test i).input z)).sum) =
            ∑ q ∈ parentAttach,
              ∑ a ∈ (tr₁ q).truncation.terms,
                ∑ c ∈ (tr₂ q).truncation.terms,
                  if a + c ∈ τ.terms then factorPairJet q a c else 0
          exact hchildRegroup
        have hremFormula : remainder i word z =
            complexIndependentJet word (fun x =>
              ((productAtlas hN₁ hN₂).raw t.sign
                ⟨t.band.castSucc, t.prefixValues⟩).value w.parent x -
              ∑ a ∈ τ.terms.attach,
                Complex.exp (-(a.val : ℂ) * Complex.exp
                  ((C.logarithm t.sign t.band t.band).value w.rate x)) *
                  ((productAtlas hN₁ hN₂).raw t.sign
                    (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a) x
              ) ((A.test i).input z) := by
          dsimp [remainder]
          rw [dif_pos hp]
        have hremJet := product_transition_output_remainder_jet
          T₁ T₂ hN₁ hN₂ L₁ L₂ Lp hEval ht hz cover₁ cover₂ w word
        have hremJet' : remainder i word z = parentConvSum - childWeightedSum := by
          calc
            _ = complexIndependentJet word (fun x =>
                ((productAtlas hN₁ hN₂).raw t.sign
                  ⟨t.band.castSucc, t.prefixValues⟩).value w.parent x -
                ∑ a : τ.terms,
                  Complex.exp (-(a.val : ℂ) * Complex.exp
                    ((C.logarithm t.sign t.band t.band).value w.rate x)) *
                    ((productAtlas hN₁ hN₂).raw t.sign
                      (PacketLabel.child t.band t.prefixValues a.val)).value (w.child a) x)
                ((A.test i).input z) := hremFormula
            _ = _ := by
              simpa [parentConvSum, fullParentConv, childWeightedSum,
                Finset.univ_eq_attach] using hremJet
        have hremBoundSplit :
            ‖remainder i word z‖ ≤ (splitCoefficient + omittedCoefficient) * decay := by
          rw [hremJet', hchildTerms]
          have hdecomp : parentConvSum - retainedPairSum =
              (parentConvSum - ∑ q ∈ parentAttach, allPairSum q) + omittedPairSum := by
            rw [hAllPairSplit]
            ring
          rw [hdecomp]
          calc
            _ ≤ ‖parentConvSum - ∑ q : ParentIndex, allPairSum q‖ +
                ‖omittedPairSum‖ := norm_add_le _ _
            _ ≤ splitCoefficient * decay + omittedCoefficient * decay :=
              add_le_add hsplitAggregate hOmittedAggregate
            _ = _ := by ring
        have hcoeff : (KlocalValid t ht word).val =
            splitCoefficient + omittedCoefficient := by
          dsimp [KlocalValid, splitCoefficient, omittedCoefficient]
        have hlocalLE : (KlocalValid t ht word).val ≤ Ktotal := by
          have h₁ : Klocal t word = (KlocalValid t ht word).val := by simp [Klocal, ht]
          rw [← h₁]
          exact hKle
        have hdecay : decay ≤ Real.exp
            (-t.budget *
              (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
          apply Real.exp_le_exp.mpr
          have hbudget : t.budget ≤ max 0 t.budget := le_max_right _ _
          have h := mul_le_mul_of_nonneg_right hbudget hS
          nlinarith
        calc
          _ ≤ (KlocalValid t ht word).val * decay := by
                rw [hcoeff]
                exact hremBoundSplit
          _ ≤ Ktotal * decay :=
            mul_le_mul_of_nonneg_right hlocalLE (Real.exp_nonneg _)
          _ ≤ Ktotal * Real.exp
              (-t.budget *
                (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
            mul_le_mul_of_nonneg_left hdecay hKtotal_nonneg
    }, rfl⟩

/-- Project the transition estimate for the fixed finite request.
Source: 04-calculus.tex:245–313. -/
theorem pairedProductTransitions_with_canonical_exists (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l) :
    ∃ need : PacketRequest m n k b → ℝ → ℝ,
      (∀ (R : PacketRequest m n k b) (W K : ℝ), need (R.raiseSideWeight W) K = need R K) ∧
      ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R)
        {W : PacketRequest m n k b} {ι : Type}
        (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
        (B : DifferentiatedPacketBounds A E)
        (L₁ : ∀ a, TailEvalOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R))
          T₁.atlas (E a))
        (L₂ : ∀ a, TailEvalOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R))
          T₂.atlas (E a))
        (Lp : ∀ a, TailEvalOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) (E a)),
        (∀ a, ProductEvalSpec hN₁ hN₂ (L₁ a) (L₂ a) (Lp a)) →
        ProductFactorTransitionsOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas A E L₁ →
        ProductFactorTransitionsOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas A E L₂ →
        ∀ K : ℝ,
          TailLabelGrowth (factorRequest T₁.atlas T₂.atlas true R)
            (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas A L₁
            (T₁.growth (factorRequest T₁.atlas T₂.atlas true R) K) →
          TailLabelGrowth (factorRequest T₁.atlas T₂.atlas false R)
            (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas A L₂
            (T₂.growth (factorRequest T₁.atlas T₂.atlas false R) K) →
          need R K ≤ R.minimumSideWeight →
          (pairedProductLeafDemand T₁ T₂ hN₁ hN₂ R hR).Refines W →
          ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
            ∃ K' : ℝ, Nonempty (∀ t ∈ (tailRequested p (π + π') R).transitions,
              { tr : TailTransitionOn (tailRequested p (π + π') R)
                  (productAtlas hN₁ hN₂) A E Lp t H K' //
                tr.truncation = sourcePrefixTruncation (productAtlas hN₁ hN₂).tree
                  t.sign t.band t.prefixValues t.budget }) := by
  obtain ⟨need, raised, _, -, transitions⟩ := pairedProductTransitions_backstep (C := C) T₁ T₂ hN₁ hN₂ hπ hπ'
  exact ⟨need, raised, transitions⟩

end

section

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π π' : Space p.val}
  {g h : Bool → LiftedFunction Tag (n + k)}
  (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
  (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)

/-- The transitions of a product tail: at an output transition of budget `M`, the factor
transitions at the fiber prefixes, one budget deeper and lowered by the other factor's
lowest child, give the remainder through `f g - P Q = (f - P) g + P (g - Q)`; the retained
products above the output truncation are paid by the same depth; the growth of the factor
children on the owning fringe is a later growth, paid by the side weight `need`, which
depends only on the request-level growth of the factors; terminal children are bounded on
the ordinary room cut into the factors' coefficient domains.
Source: 04-calculus.tex:157 to 04-calculus.tex:158 and 04-calculus.tex:280 to 04-calculus.tex:313. -/
theorem productTransitions_canonical_backstep (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l) :
    ∃ need : PacketRequest m n k b → ℝ → ℝ,
      (∀ (R : PacketRequest m n k b) (W K : ℝ), need (R.raiseSideWeight W) K = need R K) ∧
      (∀ (R : PacketRequest m n k b) c (hc : R.backstep ≤ c) K,
        need (R.withBackstep c hc) K = need R K) ∧
      (NeedBeforeCeiling need ∧
      ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R)
        {W : PacketRequest m n k b} {ι : Type}
        (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
        (B : DifferentiatedPacketBounds A E)
        (L₁ : ∀ a, TailEvalOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R))
          T₁.atlas (E a))
        (L₂ : ∀ a, TailEvalOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R))
          T₂.atlas (E a))
        (Lp : ∀ a, TailEvalOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) (E a)),
        (∀ a, ProductEvalSpec hN₁ hN₂ (L₁ a) (L₂ a) (Lp a)) →
        TailBoundsOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas A E B L₁ →
        TailBoundsOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas A E B L₂ →
        ∀ K : ℝ, PacketLabelGrowth A E (productLeafDemand T₁ T₂ hN₁ hN₂ R hR) K →
          TailLabelGrowth (factorRequest T₁.atlas T₂.atlas true R)
            (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas A L₁
            (T₁.growth (factorRequest T₁.atlas T₂.atlas true R) K) →
          TailLabelGrowth (factorRequest T₁.atlas T₂.atlas false R)
            (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas A L₂
            (T₂.growth (factorRequest T₁.atlas T₂.atlas false R) K) →
          need R K ≤ R.minimumSideWeight →
          (productLeafDemand T₁ T₂ hN₁ hN₂ R hR).Refines W →
          ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
            ∃ K' : ℝ, Nonempty (∀ t ∈ (tailRequested p (π + π') R).transitions,
              { tr : TailTransitionOn (tailRequested p (π + π') R)
                  (productAtlas hN₁ hN₂) A E Lp t H K' //
                tr.truncation = sourcePrefixTruncation (productAtlas hN₁ hN₂).tree
                  t.sign t.band t.prefixValues t.budget })) := by
  obtain ⟨need, hneed, hback, hceil, transitions⟩ :=
    pairedProductTransitions_backstep (C := C) T₁ T₂ hN₁ hN₂ hπ hπ'
  refine ⟨need, hneed, hback, hceil, ?_⟩
  intro R hR W ι A E B L₁ L₂ Lp hEval left right K _hG hGrowth₁ hGrowth₂ hside hW
  exact transitions R hR A E B L₁ L₂ Lp hEval
    ⟨left.transitionThreshold, left.transitionThreshold_expressions, left.transitionConstant, left.transition,
      ⟨left.threshold, left.threshold_expressions, left.coverage⟩⟩
    ⟨right.transitionThreshold, right.transitionThreshold_expressions, right.transitionConstant, right.transition,
      ⟨right.threshold, right.threshold_expressions, right.coverage⟩⟩
    K hGrowth₁ hGrowth₂ hside hW

/-- Project the transition estimate for the fixed finite request.
Source: 04-calculus.tex:245–313. -/
theorem productTransitions_with_canonical_exists (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l) :
    ∃ need : PacketRequest m n k b → ℝ → ℝ,
      (∀ (R : PacketRequest m n k b) (W K : ℝ), need (R.raiseSideWeight W) K = need R K) ∧
      ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R)
        {W : PacketRequest m n k b} {ι : Type}
        (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
        (B : DifferentiatedPacketBounds A E)
        (L₁ : ∀ a, TailEvalOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R))
          T₁.atlas (E a))
        (L₂ : ∀ a, TailEvalOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R))
          T₂.atlas (E a))
        (Lp : ∀ a, TailEvalOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) (E a)),
        (∀ a, ProductEvalSpec hN₁ hN₂ (L₁ a) (L₂ a) (Lp a)) →
        TailBoundsOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas A E B L₁ →
        TailBoundsOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas A E B L₂ →
        ∀ K : ℝ, PacketLabelGrowth A E (productLeafDemand T₁ T₂ hN₁ hN₂ R hR) K →
          TailLabelGrowth (factorRequest T₁.atlas T₂.atlas true R)
            (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas A L₁
            (T₁.growth (factorRequest T₁.atlas T₂.atlas true R) K) →
          TailLabelGrowth (factorRequest T₁.atlas T₂.atlas false R)
            (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas A L₂
            (T₂.growth (factorRequest T₁.atlas T₂.atlas false R) K) →
          need R K ≤ R.minimumSideWeight →
          (productLeafDemand T₁ T₂ hN₁ hN₂ R hR).Refines W →
          ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
            ∃ K' : ℝ, Nonempty (∀ t ∈ (tailRequested p (π + π') R).transitions,
              { tr : TailTransitionOn (tailRequested p (π + π') R)
                  (productAtlas hN₁ hN₂) A E Lp t H K' //
                tr.truncation = sourcePrefixTruncation (productAtlas hN₁ hN₂).tree
                  t.sign t.band t.prefixValues t.budget }) := by
  obtain ⟨need, raised, _, -, transitions⟩ := productTransitions_canonical_backstep T₁ T₂ hN₁ hN₂ hπ hπ'
  exact ⟨need, raised, transitions⟩

/-- The product transition estimate obtained by forgetting only its stored
canonical truncation identity. Source: 04-calculus.tex:280–313. -/
theorem productTransitions_backstep (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l) :
    ∃ need : PacketRequest m n k b → ℝ → ℝ,
      (∀ (R : PacketRequest m n k b) (W K : ℝ), need (R.raiseSideWeight W) K = need R K) ∧
      (∀ (R : PacketRequest m n k b) c (hc : R.backstep ≤ c) K,
        need (R.withBackstep c hc) K = need R K) ∧
      (NeedBeforeCeiling need ∧
      ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R)
        {W : PacketRequest m n k b} {ι : Type}
        (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
        (B : DifferentiatedPacketBounds A E)
        (L₁ : ∀ a, TailEvalOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R))
          T₁.atlas (E a))
        (L₂ : ∀ a, TailEvalOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R))
          T₂.atlas (E a))
        (Lp : ∀ a, TailEvalOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) (E a)),
        (∀ a, ProductEvalSpec hN₁ hN₂ (L₁ a) (L₂ a) (Lp a)) →
        TailBoundsOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas A E B L₁ →
        TailBoundsOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas A E B L₂ →
        ∀ K : ℝ, PacketLabelGrowth A E (productLeafDemand T₁ T₂ hN₁ hN₂ R hR) K →
          TailLabelGrowth (factorRequest T₁.atlas T₂.atlas true R)
            (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas A L₁
            (T₁.growth (factorRequest T₁.atlas T₂.atlas true R) K) →
          TailLabelGrowth (factorRequest T₁.atlas T₂.atlas false R)
            (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas A L₂
            (T₂.growth (factorRequest T₁.atlas T₂.atlas false R) K) →
          need R K ≤ R.minimumSideWeight →
          (productLeafDemand T₁ T₂ hN₁ hN₂ R hR).Refines W →
          ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
            ∃ K' : ℝ, Nonempty (∀ t ∈ (tailRequested p (π + π') R).transitions,
              TailTransitionOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) A E Lp t H K')) := by
  obtain ⟨need, hneed, hback, hceil, supply⟩ := productTransitions_canonical_backstep T₁ T₂ hN₁ hN₂ hπ hπ'
  refine ⟨need, hneed, hback, hceil, ?_⟩
  intro R hR W ι A E B L₁ L₂ Lp hEval TB₁ TB₂ K hK hG₁ hG₂ hside hW
  obtain ⟨H, hH, K', ⟨tr⟩⟩ := supply R hR A E B L₁ L₂ Lp hEval
    TB₁ TB₂ K hK hG₁ hG₂ hside hW
  exact ⟨H, hH, K', ⟨fun t ht => (tr t ht).val⟩⟩

/-- Project the transition estimate for the fixed finite request.
Source: 04-calculus.tex:245–313. -/
theorem productTransitions_exists (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l) :
    ∃ need : PacketRequest m n k b → ℝ → ℝ,
      (∀ (R : PacketRequest m n k b) (W K : ℝ), need (R.raiseSideWeight W) K = need R K) ∧
      ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R)
        {W : PacketRequest m n k b} {ι : Type}
        (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
        (B : DifferentiatedPacketBounds A E)
        (L₁ : ∀ a, TailEvalOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R))
          T₁.atlas (E a))
        (L₂ : ∀ a, TailEvalOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R))
          T₂.atlas (E a))
        (Lp : ∀ a, TailEvalOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) (E a)),
        (∀ a, ProductEvalSpec hN₁ hN₂ (L₁ a) (L₂ a) (Lp a)) →
        TailBoundsOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas A E B L₁ →
        TailBoundsOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas A E B L₂ →
        ∀ K : ℝ, PacketLabelGrowth A E (productLeafDemand T₁ T₂ hN₁ hN₂ R hR) K →
          TailLabelGrowth (factorRequest T₁.atlas T₂.atlas true R)
            (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas A L₁
            (T₁.growth (factorRequest T₁.atlas T₂.atlas true R) K) →
          TailLabelGrowth (factorRequest T₁.atlas T₂.atlas false R)
            (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas A L₂
            (T₂.growth (factorRequest T₁.atlas T₂.atlas false R) K) →
          need R K ≤ R.minimumSideWeight →
          (productLeafDemand T₁ T₂ hN₁ hN₂ R hR).Refines W →
          ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
            ∃ K' : ℝ, Nonempty (∀ t ∈ (tailRequested p (π + π') R).transitions,
              TailTransitionOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) A E Lp t H K') := by
  obtain ⟨need, raised, _, -, transitions⟩ := productTransitions_backstep T₁ T₂ hN₁ hN₂ hπ hπ'
  exact ⟨need, raised, transitions⟩

end

end Hilbert16.OwningSymbols
