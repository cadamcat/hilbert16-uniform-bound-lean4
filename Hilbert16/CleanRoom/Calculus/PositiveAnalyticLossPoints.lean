import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawTaylorRepresentatives
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFrameFields
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLossData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLosses
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberLosses
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputColumns
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRawSourceTools
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSourceFamilies
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.Retest.PrefixSupport
/-! # The output's raws at one source point

At a point where the members' letters of an output raw lose at most `ε' U + K'`, the output raw
loses at most `K₀ ε' U` plus a constant: the members' zero-prefix tuple lies in the window's ball,
so the operation's derivatives along it are bounded by one constant. The members' letters are
bounded at the factor points of their cross losses: at a cutoff, every member prefix of a demanded
output label is demanded and lies in its loss domain; at a join of an earlier node, every member
prefix of a demanded later label lies in its room. At a join point the join cost is positive.
Source: `03-separation.tex:174–205`, `04-calculus.tex:101–127,407–452`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Metric Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-! ## Loss domains and join points -/

section Domains

variable {C' : PacketCore Tag F n b} {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq}

theorem lossDomain_domain {E' : PacketEvaluation C' T} {sign : Bool} {α : PacketLabel m}
    {z : ℂ} (hz : z ∈ E'.lossDomain sign α) : z ∈ E'.domain sign α := by
  unfold PacketEvaluation.lossDomain at hz
  split_ifs at hz with hlt
  · exact hz.2
  · exact hz

theorem lossDomain_belowSide {E' : PacketEvaluation C' T} {sign : Bool} {α : PacketLabel m}
    {z : ℂ} (hlt : α.1.val < m) (hz : z ∈ E'.lossDomain sign α) :
    z ∈ (T.geometry.room sign ⟨α.1.val, hlt⟩).belowSide := by
  unfold PacketEvaluation.lossDomain at hz
  rw [dif_pos hlt] at hz
  exact hz.1

/-- At a point of the collar of a band the join cost of the band is positive. -/
theorem joinCost_nonneg_of_collar {sign : Bool} {node : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign node).collar) : 0 ≤ T.path.joinCost node z.re := by
  have h1 := T.geometry.good_cost sign node z hz
  have h2 := T.geometry.scale_re_positive (le_refl node) hz.1
  have h3 := mul_pos T.geometry.constant_positive (T.geometry.epsilon_positive node)
  by_contra hneg
  have h4 : T.geometry.constant * T.geometry.epsilon node * T.path.joinCost node z.re < 0 :=
    mul_neg_of_pos_of_neg h3 (lt_of_not_ge hneg)
  linarith

/-- A source of a join of an earlier node is supported in the collar of the node. -/
theorem source_mem_collar {E' : PacketEvaluation C' T} {sign : Bool} {j : Fin m}
    {Hth : RateThreshold m} (src : PacketSource E' sign j Hth) {node : Fin m}
    (hj : src.mechanism.joinIndex = some node) {z : ℂ} (hv : src.value z ≠ 0) :
    z ∈ (T.geometry.room sign node).collar := by
  obtain ⟨hlt, hmech⟩ := joinIndex_eq_some hj
  have hs := src.support hv
  rw [hmech] at hs
  exact hs

end Domains

/-! ## Coefficient bounds from the window -/

/-- The normalized derivatives of the operation along every smooth tuple with the members'
zero-prefix jets at the point are bounded by `K`, up to the length of the completed words of a
label and up to order `r`, wherever the zero-prefix tuple lies in a ball with bounded jets. -/
def RawCoeffBound (H : RegularOperation A B) (y₀ : ComplexSpace s) (ρ M : ℝ)
    (sign : Bool) (d : Fin (m + 1)) (α : Space d.val) (r : ℕ) (K : ℝ) : Prop :=
  ∀ {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq}
    (members : ∀ i, PacketEvaluation (A.core i) T) (z : ℂ),
    (fun i => ((members i).raw sign ⟨d, 0⟩).jet [] z) ∈ closedBall y₀ ρ →
    (∀ i (w : List (ComplexDerivativeSlot (n + k))), 1 ≤ w.length → w.length ≤ r →
      ‖((members i).raw sign ⟨d, 0⟩).jet w z‖ ≤ M) →
    ∀ (y : ComplexSpace (n + k) → ComplexSpace s) (W : Set (ComplexSpace (n + k))),
      IsOpen W → T.input z ∈ W → (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y x i) W) →
      MapsTo y W H.domain →
      (∀ i w, complexIndependentJet w (fun x => y x i) (T.input z) =
        ((members i).raw sign ⟨d, 0⟩).jet w z) →
      ∀ p ≤ maxWordLength A sign d α, ∀ col : Fin p → Fin s,
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r →
        ‖complexIndependentJet w (fun x => (1 / (p.factorial : ℂ)) *
          analyticCoordinateJet (List.ofFn col) H.value (y x)) (T.input z)‖ ≤ K

/-- **The coefficient bound of an output raw from the zero-prefix control.** -/
theorem exists_rawCoeffBound (H : RegularOperation A B) {y₀ : ComplexSpace s} {ρ : ℝ}
    (ball : closedBall y₀ ρ ⊆ H.domain) (sign : Bool) (d : Fin (m + 1)) (α : Space d.val)
    (r : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ RawCoeffBound H y₀ ρ M sign d α r K := by
  classical
  let f : (Σ p : Fin (maxWordLength A sign d α + 1), (Fin p.val → Fin s)) →
      ComplexSpace s → ℂ :=
    fun x y => (1 / (x.1.val.factorial : ℂ)) * analyticCoordinateJet (List.ofFn x.2) H.value y
  have hf : ∀ x, AnalyticOnNhd ℂ (f x) H.domain := fun x z hz =>
    analyticAt_const.mul (analyticCoordinateJet_on (List.ofFn x.2) H.analytic z hz)
  obtain ⟨K, hK0, hK⟩ := exists_family_jet_bound H.domain_open f hf ball r (n + k) hM
  refine ⟨K, hK0, ?_⟩
  intro Rq T members z hball hbase y V hV hx hy hyU hjet p hp col w hw
  have hyx : y (T.input z) = fun i => ((members i).raw sign ⟨d, 0⟩).jet [] z :=
    funext fun i => hjet i []
  have hyb : y (T.input z) ∈ closedBall y₀ ρ := by rw [hyx]; exact hball
  have hjets : ∀ i (w : List (ComplexDerivativeSlot (n + k))), 1 ≤ w.length → w.length ≤ r →
      ‖complexIndependentJet w (fun x => y x i) (T.input z)‖ ≤ M := fun i w h1 h2 => by
    rw [hjet i w]
    exact hbase i w h1 h2
  exact hK y V (T.input z) hV hx hy hyU hyb hjets ⟨⟨p, Nat.lt_succ_of_le hp⟩, col⟩ w hw

/-! ## Demands of the members' prefixes -/

section Demands

variable {R O : PacketRequest m n k b} (hsrc : (sourceRequest A R).Refines O)
  (h : R.Refines O) {T : PacketTest F n b O}

include hsrc in
/-- Where the smaller request demands the loss of an output label on the weakened test, the larger
request demands the loss of every member prefix it reads. -/
theorem sourceRequest_mainLossDemandAt {sign : Bool} {d : Fin (m + 1)} {α : Space d.val}
    {z : ℂ} (hd : (T.weaken h).MainLossDemandAt R sign ⟨d, α⟩ z) {β : Space d.val}
    (hβ : β ∈ sourcePrefixes A sign d α) : T.MainLossDemandAt O sign ⟨d, β⟩ z := by
  rcases hd with hd | ⟨ht, hl⟩
  · exact Or.inl (sourceRequest_mainDemandAt hsrc h hd hβ)
  · refine Or.inr ⟨ht, hsrc.1 ?_⟩
    show _ ∈ R.labels ∪ sourceLabels A R
    refine Finset.mem_union_right _ ?_
    unfold sourceLabels
    exact Finset.mem_biUnion.mpr ⟨_, hl, Finset.mem_image.mpr ⟨β, hβ, rfl⟩⟩

/-- A label whose loss is demanded is read where the members' zero prefix of its depth is read. -/
theorem readAt_of_lossDemand (members : ∀ e, PacketEvaluation (A.core e) T) {sign : Bool}
    {d : Fin (m + 1)} {μ : Space d.val} {z : ℂ}
    (hd : (T.weaken h).MainLossDemandAt R sign ⟨d, μ⟩ z)
    (hdom : ∀ e, z ∈ (members e).domain sign ⟨d, 0⟩)
    (hroom : ∃ (sg : Bool) (j : Fin m), z ∈ (T.geometry.room sg j).domain) :
    ZeroPrefixReadAt T members sign d z := by
  rcases hd with hd | ⟨ht, -⟩
  · exact readAt_of_mainDemand members
      (PacketTest.mainDemandAt_mono (T.ownerRegion_weaken_subset h) hd) hdom
  · exact ⟨hdom, Or.inr (Or.inr ⟨ht, hroom⟩)⟩

end Demands

/-! ## The output's raws at one point -/

section Output

variable (H : RegularOperation A B) (rm : Room A H.domain) {R O : PacketRequest m n k b}
  (h : R.Refines O) (hB : R.backstep = O.backstep) (htay : R.taylorOrder = O.taylorOrder)
  (hsrc : (sourceRequest A R).Refines O)
  {ι : Type} (fam : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (fam.test i))
  (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)) (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((fam.weaken h htay).test i).path u)
  (covers : ∀ i sign α z, ((fam.weaken h htay).test i).InWindow (window i) z.re →
    ((fam.weaken h htay).test i).MainDemandAt R sign α z →
    z ∈ outputDomain H ((fam.weaken h htay).test i) ((E i).weaken h)
      (fun e => (Em i e).weaken h) sign α)
  (J : AnalyticJointEstimates fam E Em)
  {Hw : RateThreshold m} {r : ℕ} (W : ZeroPrefixWindow H fam Em Hw r)
  (hwords : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r → w ∈ O.derivatives)
  (hlift : ∀ i e sign j, (Em i e).lift sign j = (E i).lift sign j)
  (hterm : ∀ i e sign, (Em i e).terminalLift sign = (E i).terminalLift sign)

local notation "Out" => outputEvaluation H rm h htay fam E Em window ready covers

/-- The constant of the loss of an output raw. -/
def rawLossConstant (A₀ : PacketTuple C s) (r : ℕ) (Kc K' : ℝ) (sign : Bool) (d : Fin (m + 1))
    (α : Space d.val) : ℝ :=
  Real.log (max 1 ((Fintype.card (CompletedPrefixTaylorIndex A₀ sign d α) : ℝ) *
    ((2 : ℝ) ^ r * Kc * ((2 : ℝ) ^ r) ^ maxWordLength A₀ sign d α))) +
    maxWordLength A₀ sign d α * K'

theorem rawLossConstant_nonneg (A₀ : PacketTuple C s) (r : ℕ) (Kc : ℝ) {K' : ℝ} (hK' : 0 ≤ K')
    (sign : Bool) (d : Fin (m + 1)) (α : Space d.val) : 0 ≤ rawLossConstant A₀ r Kc K' sign d α :=
  add_nonneg (Real.log_nonneg (le_max_left _ _)) (mul_nonneg (Nat.cast_nonneg _) hK')

include W hlift hterm in
/-- **The loss of an output raw at one point.** Where the output raw is evaluated, in the window
where the members' zero prefix of its depth is read, if the members' letters lose at most
`ε' U + K'` and `K₀ ε' ≤ ε`, the output raw loses at most `ε U` plus the loss constant. -/
theorem output_raw_loss_point (i : ι) (sign : Bool) (d : Fin (m + 1)) (α : Space d.val)
    {z : ℂ} {Kco : ℝ} (hKco0 : 0 ≤ Kco)
    (hKco : RawCoeffBound H W.center W.radius W.jetBound sign d α r Kco)
    (hzP : z ∈ (Out i).domain sign ⟨d, α⟩) (hwin : (fam.test i).InWindow Hw z.re)
    (hread : ZeroPrefixReadAt (fam.test i) (Em i) sign d z)
    {ε' U K' ε : ℝ} (hε' : 0 ≤ ε') (hU : 0 ≤ U) (hK' : 0 ≤ K')
    (habs : (maxWordLength A sign d α : ℝ) * ε' ≤ ε)
    (hb : ∀ e, ∀ ν ∈ wordLetters A sign d α e, ∀ w : List (ComplexDerivativeSlot (n + k)),
      w.length ≤ r →
      logPlusNorm (((Em i e).raw sign ⟨d, exponentCoordinates d.val ν⟩).jet w z) ≤ ε' * U + K')
    (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ r) :
    logPlusNorm (((Out i).raw sign ⟨d, α⟩).jet w z) ≤
      ε * U + rawLossConstant A r Kco K' sign d α := by
  have hball := W.admit i sign d z hwin hread
  have hball' : (fun e => ((Em i e).raw sign ⟨d, 0⟩).jet [] z) ∈ closedBall W.center W.radius :=
    closedBall_subset_closedBall (half_le_self W.radius_positive.le) hball
  have hz0 : ∀ e, z ∈ ((Em i e).weaken h).domain sign ⟨d, 0⟩ := fun e =>
    hzP.2 e 0 (zero_mem_sourcePrefixes A sign d α)
  have hzb : ∀ e, ∀ ν ∈ wordLetters A sign d α e,
      z ∈ ((Em i e).weaken h).domain sign ⟨d, exponentCoordinates d.val ν⟩ := fun e ν hν =>
    hzP.2 e _ (wordLetters_mem_sourcePrefixes hν)
  have hL : ∀ e (ν : Space d.val), (((Em i e).weaken h).raw sign ⟨d, ν⟩).lift =
      ((Out i).raw sign ⟨d, α⟩).lift := by
    intro e ν
    rw [raw_lift_depth, raw_lift_depth]
    exact depthLift_congr _ _ sign (fun j => hlift i e sign j) (hterm i e sign) d
  exact raw_loss_level H rm (Out i) (fun e => (Em i e).weaken h) sign d α hzP hL hz0 hzb
    (W.ball hball') hKco0 hε' hU hK' habs
    (hKco (fun e => (Em i e).weaken h) z hball'
      (fun e w h1 h2 => W.base i sign d z hwin hread e w h1 h2)) hb w hw

include hsrc hB hwords in
/-- The members' letters of a demanded output label at a cutoff point of their cross losses. -/
theorem letters_of_cutoff_factors {i : ι} {sign' : Bool} {j : Fin m} {z : ℂ} {cost ε₁ K₁ : ℝ}
    (hf : ∀ e', NumericalLossFactorsAt (J.member e').toUniformPacketBounds
      (J.member e').fixedSourceLossData ε₁ K₁ i sign' j z cost)
    {sign : Bool} {d : Fin (m + 1)} {α : Space d.val}
    (hd : ((fam.weaken h htay).test i).MainLossDemandAt R sign ⟨d, α⟩ z)
    (hloss : z ∈ (Out i).lossDomain sign ⟨d, α⟩) :
    ∀ e, ∀ ν ∈ wordLetters A sign d α e, ∀ w : List (ComplexDerivativeSlot (n + k)),
      w.length ≤ r →
      logPlusNorm (((Em i e).raw sign ⟨d, exponentCoordinates d.val ν⟩).jet w z) ≤
        ε₁ * cost + K₁ := by
  intro e ν hν w hw
  have hβ := wordLetters_mem_sourcePrefixes hν
  obtain ⟨hraw, -, -, -⟩ := hf e
  refine hraw sign ⟨d, _⟩ (sourceRequest_mainLossDemandAt hsrc h (T := fam.test i) hd hβ) w
    (hwords w hw) (PacketEvaluation.mem_lossDomain (fun hlt => ?_)
      ((lossDomain_domain hloss).2 e _ hβ))
  have hside := lossDomain_belowSide (α := (⟨d, α⟩ : PacketLabel m)) hlt hloss
  rw [family_geometry_weaken h hB htay i] at hside
  exact hside

include hsrc hwords in
/-- The members' letters of a demanded later output label at a join point of their cross
losses. -/
theorem letters_of_join_factors {i : ι} {node : Fin m} {z : ℂ} {V : ℝ}
    (hf : ∀ e', JoinFactorsBoundedAt fam (fun i => Em i e') i node z V)
    {sign : Bool} {l : Fin m} {α : Space l.val} (hnl : node < l)
    (hd : ((fam.weaken h htay).test i).MainDemandAt R sign ⟨l.castSucc, α⟩ z)
    (hroom : z ∈ (((fam.weaken h htay).test i).geometry.room sign l).domain)
    (hzP : z ∈ (Out i).domain sign ⟨l.castSucc, α⟩) :
    ∀ e, ∀ ν ∈ wordLetters A sign l.castSucc α e, ∀ w : List (ComplexDerivativeSlot (n + k)),
      w.length ≤ r →
      logPlusNorm (((Em i e).raw sign
        ⟨l.castSucc, exponentCoordinates l.castSucc.val ν⟩).jet w z) ≤ V := by
  intro e ν hν w hw
  have hβ := wordLetters_mem_sourcePrefixes hν
  obtain ⟨hraw, -, -, -⟩ := hf e
  exact hraw sign l _ hnl (sourceRequest_mainDemandAt hsrc h (T := fam.test i) hd hβ) w
    (hwords w hw) ((fam.test i).weaken_domain_subset h hroom) (hzP.2 e _ hβ)

end Output

#print axioms rawLossConstant_nonneg
#print axioms joinCost_nonneg_of_collar
#print axioms source_mem_collar
#print axioms exists_rawCoeffBound
#print axioms sourceRequest_mainLossDemandAt
#print axioms readAt_of_lossDemand
#print axioms output_raw_loss_point
#print axioms letters_of_cutoff_factors
#print axioms letters_of_join_factors

end Hilbert16.CleanRoom.PositiveAnalytic
