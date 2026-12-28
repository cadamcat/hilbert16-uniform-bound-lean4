import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CutoffFactorControl
import Hilbert16.CleanRoom.Calculus.FrameRateLosses
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawNumericalCrossLossAt
import Hilbert16.CleanRoom.Tools.JointLawPolynomialBlocks
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.FrameMaps.Pending.NumericalCrossLossTransport
/-! # Scalars which take their sources and factors from an estimated list

A list is estimated on one family, each member at its own finite demands. A scalar at its own demands whose sources
come from the sources of the list, whose factors are bounded by the factors of the list and whose safe columns are the
common ones can be added to the list. The members at fewer demands and the polynomials over a block of members are of
this kind.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:46–77,95–127,245–313,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial
open Hilbert16.Blueprint.RequestBoundsRestriction Hilbert16.Blueprint.FrameEstimateRestriction
open scoped BigOperators
open private numericalLossFactorsAt_mono numericalJoinLossFactorsAt_mono path_joinCost_nonneg
  from Hilbert16.FrameMaps.Pending.NumericalCrossLossTransport

variable {Tag : Type} {m n k u r t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {ι : Type}

section Losses

variable {K₁ K₂ : PacketCore Tag F n b} {O S₁ S₂ S₁' S₂' : PacketRequest m n k b} {A : ControlledPacketTests F b O ι}
  {E₁ : ∀ i, PacketEvaluation K₁ ((A.withItems S₁).test i)} {E₂ : ∀ i, PacketEvaluation K₂ ((A.withItems S₂).test i)}
  {B₁ : DifferentiatedPacketBounds (A.withItems S₁) E₁} {B₂ : DifferentiatedPacketBounds (A.withItems S₂) E₂}
  {H H' : RateThreshold m} {ε c c' w : ℝ}

/-- The factors of one scalar at the points of a region of one member of the family, with a given join band and cost. -/
private def LossesOver (B : DifferentiatedPacketBounds (A.withItems S₁) E₁) (H : RateThreshold m) (ε c w : ℝ)
    (i : ι) (sign : Bool) (band : Fin m) (join : Option (Fin m)) (cost : ℂ → ℝ) (region : Set ℂ) : Prop :=
  (join = none → ∀ z ∈ region, H.Ready (A.test i).path z.re →
    NumericalLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData ε c i sign band z (cost z)) ∧
  ∀ j, join = some j → ∀ z ∈ region, H.Ready (A.test i).path z.re →
    NumericalJoinLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData ε c w i sign j z

/-- The losses at a source are read at every source with the same member, band and join. -/
private theorem CrossLossBetween.move {S₃ : PacketRequest m n k b} {K₃ : PacketCore Tag F n b}
    {E₃ : ∀ i, PacketEvaluation K₃ ((A.withItems S₃).test i)} {B₃ : DifferentiatedPacketBounds (A.withItems S₃) E₃}
    {old : PacketSourceIndex B₂.toUniformPacketBounds} (src : PacketSourceIndex B₃.toUniformPacketBounds)
    (member : old.member = src.member) (sign : old.sign = src.sign) (band : old.band = src.band)
    (join : src.term.mechanism.joinIndex = old.term.mechanism.joinIndex)
    (loss : CrossLossBetween B₁ B₂ old H ε c w) :
    LossesOver B₁ H ε c w src.member src.sign src.band src.term.mechanism.joinIndex old.term.cost old.active := by
  have paid : LossesOver B₁ H ε c w old.member old.sign old.band old.term.mechanism.joinIndex old.term.cost
    old.active := loss
  obtain ⟨cost, same⟩ : ∃ cost, old.term.cost = cost := ⟨_, rfl⟩
  rw [same] at paid ⊢
  rwa [← join, member, sign, band] at paid

/-- Restricted estimates have the losses of the given ones, at a larger constant and a higher threshold.
Source: `03-separation.tex:174–204`; `04-calculus.tex:407–429`. -/
theorem CrossLossBetween.read {E₁' : ∀ i, PacketEvaluation K₁ ((A.withItems S₁').test i)}
    {E₂' : ∀ i, PacketEvaluation K₂ ((A.withItems S₂').test i)}
    {B₁' : DifferentiatedPacketBounds (A.withItems S₁') E₁'} {B₂' : DifferentiatedPacketBounds (A.withItems S₂') E₂'}
    (first : ReadsEstimates B₁ B₁') (second : ReadsEstimates B₂ B₂')
    (loss : ∀ src, CrossLossBetween B₁ B₂ src H ε c w) (le : c ≤ c')
    (ready : ∀ i v, H'.Ready (A.test i).path v → H.Ready (A.test i).path v)
    (src : PacketSourceIndex B₂'.toUniformPacketBounds) : CrossLossBetween B₁' B₂' src H' ε c' w := by
  obtain ⟨old, member, sign, band, join, cost, _, active⟩ := second.source src
  have paid := CrossLossBetween.move src member sign band join (loss old)
  rw [← cost] at paid
  refine ⟨fun none z hz here => ?_, fun j some z hz here => ?_⟩
  · have positive := (src.term.cost_positive z (PacketSourceIndex.mem_room_of_mem_active hz)
      (PacketSourceIndex.ready_of_mem_active hz) hz.2).le
    exact numericalLossFactorsAt_mono le_rfl le positive
      (first.factors _ _ _ _ _ _ _ (paid.1 none z (active z hz) (ready _ _ here)))
  · exact numericalJoinLossFactorsAt_mono le_rfl le
      (path_joinCost_nonneg ((A.withItems S₂').test src.member) src.sign src.band j
        (PacketSourceIndex.mem_room_of_mem_active hz))
      (first.join_factors _ _ _ _ _ _ _ (paid.2 j some z (active z hz) (ready _ _ here)))

end Losses

variable {W : ListRequest m n k u b} {A : ControlledPacketTests F b W.controls ι} {Z : Fin u → FrameAtom C}
  {B : OwnEstimates W A Z} {cut : RateThreshold m} {y : FrameAtom C} {S S' : PacketRequest m n k b}

/-- The scales of the determinations at a point have logarithmic size at most the given number.
Source: `03-separation.tex:174–204`; `04-calculus.tex:407–415`. -/
def ScalesBounded {O : PacketRequest m n k b} (T : PacketTest F n b O) (z : ℂ) (V : ℝ) : Prop :=
  ∀ sign (j l : Fin m), j ≤ l → z ∈ (T.geometry.room sign j).domain →
    |((T.geometry.determination sign j).scale l z).re| + logPlusNorm ((T.geometry.determination sign j).scale l z) ≤ V

/-- A scalar on a family with its own demands whose sources, factors and safe columns come from an
estimated list, past one common threshold and with the join weight of the list. The factors are transported at the
points past that threshold.
Source: `03-separation.tex:149–205`; `04-calculus.tex:407–452`. -/
structure SourcedOn (B : OwnEstimates W A Z) (cut : RateThreshold m) (y : FrameAtom C) {S : PacketRequest m n k b}
    (U : ControlledPacketTests F b (W.controls.withItems S) ι) (g : PacketRequest m n k b → ℝ) where
  evaluation : ∀ i, PacketEvaluation y.core (U.test i)
  bounds : DifferentiatedPacketBounds U evaluation
  growth : ∀ Q, Q.Refines (W.controls.withItems S) → PacketLabelGrowth U evaluation Q (g Q)
  ready : ∀ i v, cut.Ready (A.test i).path v → bounds.threshold.Ready (A.test i).path v
  own_losses : NumericalSourceLossesOn evaluation bounds
  source_origin : ∀ src : PacketSourceIndex bounds.toUniformPacketBounds,
    ∃ (e : Fin u) (old : PacketSourceIndex (B.bounds e).toUniformPacketBounds),
      old.member = src.member ∧ old.sign = src.sign ∧ old.band = src.band ∧
      src.term.mechanism.joinIndex = old.term.mechanism.joinIndex ∧
      ∀ z ∈ src.active, cut.Ready (A.test src.member).path z.re →
        z ∈ old.active ∧ (src.term.mechanism.joinIndex = none → src.term.cost z = old.term.cost z)
  factor_transport : ∃ κ offset : ℝ, 0 ≤ κ ∧ 0 ≤ offset ∧
    (∀ η c η' c' : ℝ, 0 ≤ η → 0 ≤ c → 0 ≤ η' → 0 ≤ c' → ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (cost : ℝ),
      0 ≤ cost → z ∈ ((A.test i).geometry.room sign j).domain → cut.Ready (A.test i).path z.re →
      ScalesBounded (A.test i) z (η' * cost + c') →
      (∀ e, NumericalLossFactorsAt (B.bounds e).toUniformPacketBounds (B.bounds e).fixedSourceLossData
        η c i sign j z cost) →
      NumericalLossFactorsAt bounds.toUniformPacketBounds bounds.fixedSourceLossData (κ * (η + η'))
        (κ * (c + c') + offset) i sign j z cost) ∧
    ∀ η c : ℝ, 0 ≤ η → 0 ≤ c → ∀ (w : ℝ) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ), cut.Ready (A.test i).path z.re →
      (∀ e, NumericalJoinLossFactorsAt (B.bounds e).toUniformPacketBounds (B.bounds e).fixedSourceLossData
        η c w i sign j z) →
      NumericalJoinLossFactorsAt bounds.toUniformPacketBounds bounds.fixedSourceLossData (κ * η) (κ * c + offset)
        w i sign j z
  source_room : ∀ (src : PacketSourceIndex bounds.toUniformPacketBounds) j, src.term.mechanism.joinIndex = some j →
    B.joinWeight * (A.test src.member).geometry.constant * (A.test src.member).geometry.epsilon j ≤
      bounds.joinReserve * (src.term.precision * src.term.costLower)
  column : ∀ i v, (∀ e, SafeColumn (B.evaluation e i) (B.bounds e).threshold (B.bounds e).constant v) →
    SafeColumn (evaluation i) bounds.threshold bounds.constant v

/-- A scalar on the family of an estimated list at its own demands. -/
abbrev ListMember (B : OwnEstimates W A Z) (cut : RateThreshold m) (y : FrameAtom C) (S : PacketRequest m n k b)
    (g : PacketRequest m n k b → ℝ) := SourcedOn B cut y (A.withItems S) g

namespace ListMember

variable {g g' : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 800000 in
/-- The losses of a scalar at the sources of another one are bounded by those of the list.
Source: `03-separation.tex:174–204`; `04-calculus.tex:59–72,407–429`. -/
theorem crossLosses {y' : FrameAtom C} (target : ListMember B cut y S g) (source : ListMember B cut y' S' g')
    (numerical : CommonFar A cut) (common : ∀ i v, cut.Ready (A.test i).path v → B.threshold.Ready (A.test i).path v)
    (ε : ℝ) (positive : 0 < ε) :
    ∃ (c : ℝ) (H : RateThreshold m), 0 ≤ c ∧ CommonFar A H ∧ ∀ src,
      CrossLossBetween target.bounds source.bounds src H ε c B.joinWeight := by
  obtain ⟨κ, offset, large, nonnegative, cutoffs, joins⟩ := target.factor_transport
  obtain ⟨η, ηpos, twice, once⟩ : ∃ η : ℝ, 0 < η ∧ κ * (η + η) ≤ ε ∧ κ * η ≤ ε := by
    have wide : 0 < 2 * (κ + 1) := by positivity
    refine ⟨ε / (2 * (κ + 1)), div_pos positive wide, ?_, ?_⟩
    · rw [← two_mul, ← mul_assoc, ← mul_div_assoc, div_le_iff₀ wide]
      nlinarith
    · rw [← mul_div_assoc, div_le_iff₀ wide]
      nlinarith
  obtain ⟨c₀, H₀, hc₀, rates₀, losses⟩ := B.cross_losses η ηpos
  choose own Hown hown ratesOwn ownLosses using fun e => B.own_losses e η ηpos
  let c : ℝ := c₀ + ∑ e, own e
  let H : RateThreshold m := ⟨H₀.comparisons ++ (List.finRange u).flatMap fun e => (Hown e).comparisons⟩
  have sum : 0 ≤ ∑ e, own e := Finset.sum_nonneg fun e _ => hown e
  have hc : 0 ≤ c := add_nonneg hc₀ sum
  have least : c₀ ≤ c := le_add_of_nonneg_right sum
  have leastOwn (e : Fin u) : own e ≤ c :=
    (Finset.single_le_sum (f := own) (fun e _ => hown e) (Finset.mem_univ e)).trans (le_add_of_nonneg_left hc₀)
  have rates : CommonFar A H := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact rates₀ d hd
    · obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hd
      exact ratesOwn e d he
  have raised : κ * c + offset ≤ κ * (c + c) + offset :=
    add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hc) large) le_rfl
  refine ⟨κ * (c + c) + offset, ⟨cut.comparisons ++ H.comparisons⟩,
    add_nonneg (mul_nonneg large (add_nonneg hc hc)) nonnegative,
    numerical.append rates, fun src => ?_⟩
  obtain ⟨e', old, member, sign, band, join, active⟩ := source.source_origin src
  have pay (e : Fin u) := CrossLossBetween.move src member sign band join (losses e e' old)
  have reach (v : ℝ) (h : RateThreshold.Ready ⟨cut.comparisons ++ H.comparisons⟩ (A.test src.member).path v) :
      cut.Ready (A.test src.member).path v ∧ (∀ e, RateThreshold.Ready ⟨(B.bounds e).threshold.comparisons ++
        (B.bounds e').threshold.comparisons ++ H₀.comparisons⟩ (A.test src.member).path v) ∧
      RateThreshold.Ready ⟨(B.bounds e').threshold.comparisons ++ (Hown e').comparisons⟩ (A.test src.member).path v := by
    have base : cut.Ready (A.test src.member).path v := fun d hd => h d (List.mem_append_left _ hd)
    refine ⟨base, fun e d hd => ?_, fun d hd => ?_⟩
    · rcases List.mem_append.mp hd with hd | hd
      · rcases List.mem_append.mp hd with hd | hd
        · exact B.bounds_ready e _ _ (common _ _ base) d hd
        · exact B.bounds_ready e' _ _ (common _ _ base) d hd
      · exact h d (List.mem_append_right _ (List.mem_append_left _ hd))
    · rcases List.mem_append.mp hd with hd | hd
      · exact B.bounds_ready e' _ _ (common _ _ base) d hd
      · exact h d (List.mem_append_right _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨e', List.mem_finRange e', hd⟩)))
  refine ⟨fun none z hz here => ?_, fun j some z hz here => ?_⟩
  · obtain ⟨base, all, late⟩ := reach z.re here
    obtain ⟨inside, same⟩ := active z hz base
    have cost := same none
    have costs := (src.term.cost_positive z (PacketSourceIndex.mem_room_of_mem_active hz)
      (PacketSourceIndex.ready_of_mem_active hz) hz.2).le
    have here : z ∈ ((A.test src.member).geometry.room src.sign src.band).domain :=
      PacketSourceIndex.mem_room_of_mem_active hz
    have factors (e : Fin u) : NumericalLossFactorsAt (B.bounds e).toUniformPacketBounds
        (B.bounds e).fixedSourceLossData η c src.member src.sign src.band z (src.term.cost z) := by
      have h := (pay e).1 none z inside (all e)
      rw [← cost] at h
      exact numericalLossFactorsAt_mono le_rfl least costs h
    have scales : ScalesBounded (A.test src.member) z (η * src.term.cost z + c) := by
      have h : ∀ i, old.member = i → RateThreshold.Ready ⟨(B.bounds e').threshold.comparisons ++
          (Hown e').comparisons⟩ (A.test i).path z.re → ScalesBounded (A.test i) z (η * src.term.cost z + c) := by
        rintro i rfl late sign' j' l le room
        rw [cost]
        exact ((ownLosses e').cutoff_scale_loss old (join.symm.trans none) sign' j' l le z inside late room).trans
          (add_le_add le_rfl (leastOwn e'))
      exact h _ member late
    exact numericalLossFactorsAt_mono twice le_rfl costs
      (cutoffs η c η c ηpos.le hc ηpos.le hc src.member src.sign src.band z (src.term.cost z) costs here base scales
        factors)
  · obtain ⟨base, all, _⟩ := reach z.re here
    have factors (e : Fin u) : NumericalJoinLossFactorsAt (B.bounds e).toUniformPacketBounds
        (B.bounds e).fixedSourceLossData η c B.joinWeight src.member src.sign j z :=
      numericalJoinLossFactorsAt_mono le_rfl least (path_joinCost_nonneg ((A.withItems (W.items e)).test src.member)
        src.sign src.band j (PacketSourceIndex.mem_room_of_mem_active hz))
        ((pay e).2 j some z (active z hz base).1 (all e))
    exact numericalJoinLossFactorsAt_mono once raised (path_joinCost_nonneg ((A.withItems S').test src.member)
      src.sign src.band j (PacketSourceIndex.mem_room_of_mem_active hz))
      (joins η c ηpos.le hc B.joinWeight src.member src.sign j z base factors)

/-- The estimates of a member at fewer demands. -/
theorem restrict (M : ListMember B cut y S g) (small : (W.controls.withItems S').Refines (W.controls.withItems S)) :
    ∃ M' : ListMember B cut y S' g, ReadsEstimates M.bounds M'.bounds := by
  obtain ⟨E, D, reads⟩ := restrictsTo_items A small M.evaluation M.bounds
  refine ⟨{
    evaluation := E
    bounds := D
    growth := fun Q hQ => reads.growth Q _ (M.growth Q (hQ.trans small))
    ready := fun i v h => reads.threshold.symm ▸ M.ready i v h
    own_losses := reads.losses M.own_losses
    source_origin := fun src => ?_
    factor_transport := ?_
    source_room := fun src j hj => ?_
    column := fun i v h => reads.column i v (M.column i v h) }, reads⟩
  · obtain ⟨mid, member, sign, band, join, cost, _, active⟩ := reads.source src
    obtain ⟨e, old, member', sign', band', join', active'⟩ := M.source_origin mid
    exact ⟨e, old, member'.trans member, sign'.trans sign, band'.trans band, join.trans join', fun z hz h =>
      ⟨(active' z (active z hz) (member ▸ h)).1, fun none => (congrFun cost z).trans
        ((active' z (active z hz) (member ▸ h)).2 (join.symm.trans none))⟩⟩
  · obtain ⟨κ, offset, large, nonnegative, cutoffs, joins⟩ := M.factor_transport
    exact ⟨κ, offset, large, nonnegative,
      fun η c η' c' hη hc hη' hc' i sign j z cost hcost hz ready scales h =>
        reads.factors _ _ _ _ _ _ _ (cutoffs η c η' c' hη hc hη' hc' i sign j z cost hcost hz ready scales h),
      fun η c hη hc w i sign j z ready h => reads.join_factors _ _ _ _ _ _ _ (joins η c hη hc w i sign j z ready h)⟩
  · obtain ⟨old, member, _, _, join, _, reserve, _⟩ := reads.source src
    have h := M.source_room old j (join ▸ hj)
    rwa [← reserve, member] at h

/-- A higher common threshold. -/
def raise {cut' : RateThreshold m} (M : ListMember B cut y S g)
    (above : ∀ i v, cut'.Ready (A.test i).path v → cut.Ready (A.test i).path v) : ListMember B cut' y S g :=
  { M with
    ready := fun i v h => M.ready i v (above i v h)
    source_origin := fun src => by
      obtain ⟨e, old, member, sign, band, join, active⟩ := M.source_origin src
      exact ⟨e, old, member, sign, band, join, fun z hz h => active z hz (above _ _ h)⟩
    factor_transport := by
      obtain ⟨κ, offset, large, nonnegative, cutoffs, joins⟩ := M.factor_transport
      exact ⟨κ, offset, large, nonnegative,
        fun η c η' c' hη hc hη' hc' i sign j z cost hcost hz ready =>
          cutoffs η c η' c' hη hc hη' hc' i sign j z cost hcost hz (above _ _ ready),
        fun η c hη hc w i sign j z ready => joins η c hη hc w i sign j z (above _ _ ready)⟩ }

/-- A member of the list at its own demands. -/
def own (B : OwnEstimates W A Z) (common : ∀ i v, cut.Ready (A.test i).path v → B.threshold.Ready (A.test i).path v)
    (e : Fin u) (growth : ∀ Q, Q.Refines (W.member e) →
      PacketLabelGrowth (A.withItems (W.items e)) (B.evaluation e) Q (g Q)) :
    ListMember B cut (Z e) (W.items e) g where
  evaluation := B.evaluation e
  bounds := B.bounds e
  growth := growth
  ready i v h := B.bounds_ready e i v (common i v h)
  own_losses := B.own_losses e
  source_origin src := ⟨e, src, rfl, rfl, rfl, rfl, fun _ hz _ => ⟨hz, fun _ => rfl⟩⟩
  factor_transport := ⟨1, 0, zero_le_one, le_rfl,
    fun η c η' c' _ _ hη' hc' i sign j z cost hcost _ _ _ h => by
      rw [one_mul, one_mul, add_zero]
      exact numericalLossFactorsAt_mono (le_add_of_nonneg_right hη') (le_add_of_nonneg_right hc') hcost (h e),
    fun η c _ _ w i sign j z _ h => by rw [one_mul, one_mul, add_zero]; exact h e⟩
  source_room := B.join_room e
  column _ _ h := h e

end ListMember

/-- A scalar which takes its sources from a list of members with only cutoff sources has only cutoff sources. -/
theorem SourcedOn.cutoff_sources {g : PacketRequest m n k b → ℝ}
    {U : ControlledPacketTests F b (W.controls.withItems S) ι} (M : SourcedOn B cut y U g)
    (cutoffs : ∀ e (src : PacketSourceIndex (B.bounds e).toUniformPacketBounds), src.term.mechanism.joinIndex = none)
    (src : PacketSourceIndex M.bounds.toUniformPacketBounds) : src.term.mechanism.joinIndex = none := by
  obtain ⟨e, old, -, -, -, join, -⟩ := M.source_origin src
  exact join.trans (cutoffs e old)

/-- **A member of an estimated list keeps the cutoff control.** When every member of the list has the cutoff control
past the list threshold, a scalar on the family which takes its factors from the list has the cutoff control past its
cut. Source: `03-separation.tex:149–158,174–191`; `04-calculus.tex:407–415`. -/
theorem ListMember.cutoffControl {g : PacketRequest m n k b → ℝ} (M : ListMember B cut y S g)
    (control : ∀ e, CutoffFactorControl (A.withItems (W.items e)) (B.bounds e) B.threshold)
    (common : ∀ i v, cut.Ready (A.test i).path v → B.threshold.Ready (A.test i).path v) :
    CutoffFactorControl (A.withItems S) M.bounds cut := by
  obtain ⟨κ, offset, hκ, hoffset, cutoffs, -⟩ := M.factor_transport
  choose κe ce hκe hce old using control
  let κ₀ : ℝ := ∑ e, κe e
  let c₀ : ℝ := ∑ e, ce e
  have κ0 : 0 ≤ κ₀ := Finset.sum_nonneg fun e _ => hκe e
  have c0 : 0 ≤ c₀ := Finset.sum_nonneg fun e _ => hce e
  refine ⟨κ * (κ₀ + 1), κ * (c₀ + 0) + offset, mul_nonneg hκ (add_nonneg κ0 zero_le_one),
    add_nonneg (mul_nonneg hκ (add_nonneg c0 le_rfl)) hoffset, ?_⟩
  intro i sign j z V below ready scales entering
  have plus (v : ℂ) : 0 ≤ logPlusNorm v := Real.log_nonneg (le_max_left _ _)
  have V0 : 0 ≤ V := (add_nonneg (abs_nonneg _) (plus _)).trans (scales sign j j le_rfl below.1)
  refine cutoffs κ₀ c₀ 1 0 κ0 c0 zero_le_one le_rfl i sign j z V V0 below.1 ready ?_ ?_
  · intro sign' p l hpl hz
    rw [one_mul, add_zero]
    exact scales sign' p l hpl hz
  · intro e
    exact numericalLossFactorsAt_mono
      (Finset.single_le_sum (f := κe) (fun e _ => hκe e) (Finset.mem_univ e))
      (Finset.single_le_sum (f := ce) (fun e _ => hce e) (Finset.mem_univ e)) V0
      (old e i sign j z V below (common i _ ready) scales entering)

/-- The joint estimates of scalars which take their sources and factors from one estimated list.
Source: `03-separation.tex:149–205`; `04-calculus.tex:46–77,95–127,407–429`. -/
def listEstimates {items : Fin t → PacketRequest m n k b} {L : Fin t → FrameAtom C}
    (numerical : CommonFar A cut) (names : ∀ d ∈ cut.comparisons, ∃ e ∈ A.threshold.comparisons, d.1 = e.1)
    (common : ∀ i v, cut.Ready (A.test i).path v → B.threshold.Ready (A.test i).path v)
    {G : Fin t → PacketRequest m n k b → ℝ} (M : ∀ e, ListMember B cut (L e) (items e) (G e))
    (rates : CommonFar A A.threshold) :
    OwnEstimates (⟨W.controls, items⟩ : ListRequest m n k t b) A L where
  evaluation e := (M e).evaluation
  bounds e := (M e).bounds
  threshold := cut
  threshold_expressions := names
  bounds_ready e := (M e).ready
  bounds_rates e := commonFar_of_names rates (M e).bounds.threshold_expressions
  joinWeight := B.joinWeight
  joinWeight_nonnegative := B.joinWeight_nonnegative
  join_room e := (M e).source_room
  own_losses e := (M e).own_losses
  cross_losses ε positive := by
    classical
    choose c H nonnegative rates losses using fun q : Fin t × Fin t =>
      (M q.1).crossLosses (M q.2) numerical common ε positive
    let pairs := (Finset.univ : Finset (Fin t × Fin t)).toList
    refine ⟨∑ q, c q, ⟨pairs.flatMap fun q => (H q).comparisons⟩, Finset.sum_nonneg fun q _ => nonnegative q, ?_, ?_⟩
    · intro d hd
      obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hd
      exact rates q d hq
    · intro e e' src
      have le : c (e, e') ≤ ∑ q, c q := Finset.single_le_sum (f := c) (fun q _ => nonnegative q) (Finset.mem_univ _)
      have pay := losses (e, e') src
      have reach (v : ℝ) (h : RateThreshold.Ready ⟨(M e).bounds.threshold.comparisons ++
          (M e').bounds.threshold.comparisons ++ (pairs.flatMap fun q => (H q).comparisons)⟩ (A.test src.member).path v) :
          (H (e, e')).Ready (A.test src.member).path v := fun d hd => h d (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨(e, e'), Finset.mem_toList.mpr (Finset.mem_univ _), hd⟩))
      refine ⟨fun none z hz here => ?_, fun j some z hz here => ?_⟩
      · have costs := (src.term.cost_positive z (PacketSourceIndex.mem_room_of_mem_active hz)
          (PacketSourceIndex.ready_of_mem_active hz) hz.2).le
        exact numericalLossFactorsAt_mono le_rfl le costs (pay.1 none z hz (reach _ here))
      · exact numericalJoinLossFactorsAt_mono le_rfl le
          (path_joinCost_nonneg ((A.withItems (items e')).test src.member) src.sign src.band j
            (PacketSourceIndex.mem_room_of_mem_active hz)) (pay.2 j some z hz (reach _ here))
  safe_columns i a after ready := by
    obtain ⟨v, inside, safe⟩ := B.safe_columns i a after fun v hv => common i v (ready v hv)
    exact ⟨v, inside, fun e => (M e).column i v safe⟩
  cutoff_sources e := (M e).cutoff_sources B.cutoff_sources
  cutoff_control e := (M e).cutoffControl B.cutoff_control common

/-- The estimates of a block of members of a list at common demands, as the estimates of a frame.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:46–77,95–127,291–313,407–429`. -/
theorem OwnEstimates.block (B : OwnEstimates W A Z) (index : Fin r → Fin u) (X : PacketRequest m n k b)
    (small : ∀ e, (W.controls.withItems X).Refines (W.member (index e))) (G : Fin u → PacketRequest m n k b → ℝ)
    (growth : ∀ e Q, Q.Refines (W.member e) → PacketLabelGrowth (A.withItems (W.items e)) (B.evaluation e) Q (G e Q)) :
    ∃ (start : ∀ e i, PacketEvaluation (Z (index e)).core ((A.withItems X).test i))
      (J : FrameEstimates (A.withItems X) r (fun e => Z (index e)) start (fun _ _ _ _ => True)),
      J.commonThreshold = B.threshold ∧ J.growthBound = (fun e => G (index e)) ∧
      (∀ e e', J.crossJoinWeight e e' = B.joinWeight) ∧
      (∀ e, ReadsEstimates (B.bounds (index e)) (J.bounds e)) ∧ FrameRatePairLosses J ∧ FrameRateSourceLosses J := by
  choose E D reads using fun e => restrictsTo_items A (small e) (B.evaluation (index e)) (B.bounds (index e))
  have ready (e : Fin r) (i : ι) (v : ℝ) (h : B.threshold.Ready (A.test i).path v) :
      (D e).threshold.Ready (A.test i).path v := (reads e).threshold.symm ▸ B.bounds_ready (index e) i v h
  have room (e : Fin r) (src : PacketSourceIndex (D e).toUniformPacketBounds) (j : Fin m)
      (hj : src.term.mechanism.joinIndex = some j) :
      B.joinWeight * (A.test src.member).geometry.constant * (A.test src.member).geometry.epsilon j ≤
        (D e).joinReserve * (src.term.precision * src.term.costLower) := by
    obtain ⟨old, member, _, _, join, _, reserve, _⟩ := (reads e).source src
    have h := B.join_room (index e) old j (join ▸ hj)
    rwa [← reserve, member] at h
  have losses (ε : ℝ) (positive : 0 < ε) : ∃ (c : ℝ) (H : RateThreshold m), 0 ≤ c ∧ CommonFar A H ∧
      ∀ e e' (src : PacketSourceIndex (D e').toUniformPacketBounds),
        NumericalCrossLossAt (D e).toUniformPacketBounds (D e).fixedSourceLossData src
          ⟨(D e).threshold.comparisons ++ (D e').threshold.comparisons ++ H.comparisons⟩ ε c B.joinWeight := by
    obtain ⟨c, H, nonnegative, rates, pay⟩ := B.cross_losses ε positive
    refine ⟨c, H, nonnegative, rates, fun e e' src => ?_⟩
    refine CrossLossBetween.read (reads e) (reads e') (pay (index e) (index e')) le_rfl (fun i v h => ?_) src
    rwa [(reads e).threshold, (reads e').threshold] at h
  refine ⟨E, {
    evaluation := E
    same_lifts := fun _ _ _ _ => rfl
    good_evaluation := fun _ _ => trivial
    growthBound := fun e => G (index e)
    growth := fun e Q hQ => (reads e).growth Q _ (growth (index e) Q (hQ.trans (small e)))
    bounds := D
    commonThreshold := B.threshold
    common_threshold_expressions := B.threshold_expressions
    common_comparisons_diverge := fun i e he => ?_
    bounds_ready := ready
    crossJoinWeight := fun _ _ => B.joinWeight
    crossJoinWeight_nonnegative := fun _ _ => B.joinWeight_nonnegative
    cross_loss := fun e e' ε positive => ?_
    cross_join_room := fun _ e' => room e'
    common_join_room := ⟨B.joinWeight, B.joinWeight_nonnegative, fun _ _ => le_rfl, room⟩
    common_safe_columns := fun i a after far => ?_ }, rfl, rfl, fun _ _ => rfl, reads, losses,
    fun e => (reads e).losses (B.own_losses (index e))⟩
  · obtain ⟨d, hd, same⟩ := B.threshold_expressions e he
    rw [same]
    exact A.comparisons_diverge i d hd
  · obtain ⟨c, H, nonnegative, rates, pay⟩ := losses ε positive
    refine ⟨c, H, fun d hd => rates.expressions d hd, fun K H' le sub => ⟨nonnegative.trans le, fun base base' src => ?_⟩⟩
    refine Hilbert16.FrameMaps.numericalCrossLossAt_mono (pay e e' src) le fun v h d hd => ?_
    rcases List.mem_append.mp hd with hd | hd
    · rcases List.mem_append.mp hd with hd | hd
      · exact h d (base d hd)
      · exact h d (base' d hd)
    · exact h d (sub d hd)
  · obtain ⟨v, inside, safe⟩ := B.safe_columns i a after far
    exact ⟨v, inside, fun e => (reads e).column i v (safe (index e))⟩

#print axioms CrossLossBetween.read
#print axioms ListMember.crossLosses
#print axioms ListMember.restrict
#print axioms listEstimates
#print axioms SourcedOn.cutoff_sources
#print axioms ListMember.cutoffControl
#print axioms OwnEstimates.block

end Hilbert16.CleanRoom.JointGrowth
