import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitPathEquation
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealTimeUnknownPoint
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockMixedWeights
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.RealTimeInputWeights
import Hilbert16.CleanRoom.Calculus.RealTimeMixedWeights
import Hilbert16.ImplicitRoots.Frames
/-! # Weighted time jets at a real sample of an old packet -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.ImplicitRoots Hilbert16.EliminationNumerics
open scoped BigOperators ContDiff Topology

variable {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- The free source frame is the middle block of the real equation's
source–unknown coordinate order. -/
def timePacketFreeSlots (n k q : ℕ) : Fin k ↪ Fin ((n + k) + q) :=
  (Fin.natAddEmb n).trans (Fin.castAddEmb q)

private def timePacketOrdinarySlots (n k q : ℕ) : Set (Fin ((n + k) + q)) :=
  range (fun l : Fin n => Fin.castAdd q (Fin.castAdd k l))

private theorem timePacket_sourceSlots (n k q : ℕ) :
    range (Fin.castAdd q : Fin (n + k) → Fin ((n + k) + q)) =
      timePacketOrdinarySlots n k q ∪ range (timePacketFreeSlots n k q) := by
  ext i
  constructor
  · rintro ⟨l, rfl⟩
    refine Fin.addCases (fun t => ?_) (fun t => ?_) l
    · exact Or.inl ⟨t, rfl⟩
    · exact Or.inr ⟨t, rfl⟩
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨Fin.castAdd k t, rfl⟩
    · exact ⟨Fin.natAdd n t, rfl⟩

private def mixedChainCount (p a : ℕ) : ℝ :=
  ∑ c : OrderedFinpartition a, (p : ℝ) ^ c.length

private theorem mixedChainCount_nonneg (p a : ℕ) : 0 ≤ mixedChainCount p a := by
  unfold mixedChainCount
  positivity

/-- Sum of the finite chain-rule constants through the requested order. -/
def timeJetChainCount (p d : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (d + 1), mixedChainCount p a

theorem timeJetChainCount_nonneg (p d : ℕ) : 0 ≤ timeJetChainCount p d :=
  Finset.sum_nonneg fun a _ => mixedChainCount_nonneg p a

private theorem mixedChainCount_le (p : ℕ) {a d : ℕ} (h : a ≤ d) :
    mixedChainCount p a ≤ timeJetChainCount p d :=
  Finset.single_le_sum (f := mixedChainCount p) (fun j _ => mixedChainCount_nonneg p j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

/-- The selected old mixed derivative estimates pay the time derivatives of
the actual real equation after substitution of the input path. The factor
depends on the request, while the modulus includes the ordinary sampled jets
and the smallest clock. Source: `04-calculus.tex:46–77,588–605,683–687,856–869`. -/
theorem realTimePacket_frameBounds
    (A : ControlledPacketTests F b R ι) (i : ι) (sign : Bool) (band : Fin m) (first : band.val = 0)
    {P : RealRegularImplicitProblem (n + k) q} {u : ℝ} {x : Space q}
    (inside : (u : ℂ) ∈ ((A.test i).geometry.room sign band).domain)
    (ordered : Antitone (fun j => (A.test i).path.referenceLog j u))
    {d : ℕ} (order : d ≤ R.jetOrder) (slow : VanishingModulus)
    (ordinary : ∀ l r, 1 ≤ r → r ≤ d →
      ‖realJet r (fun t => ((A.test i).ordinary.real_reference t l : ℂ)) u‖ ≤ slow.value u)
    (equationSmooth : ContDiffAt ℝ d P.equation (Fin.append (packetRealSourcePath (A.test i) u) x))
    {C : ℝ}
    (bounds : ∀ r, 1 ≤ r → r ≤ d → ∀ word : Fin r → Fin ((n + k) + q),
      (∀ j, word j ∉ range (timePacketFreeSlots n k q)) →
      ‖iteratedFDeriv ℝ r P.equation (Fin.append (packetRealSourcePath (A.test i) u) x)
        (fun j => (realFrame ((n + k) + q)).vec (word j))‖ ≤ C)
    (decay : ∀ r, 1 ≤ r → r ≤ d → ∀ (word : Fin r → Fin ((n + k) + q)) l,
      (∃ j, word j = timePacketFreeSlots n k q l) →
      (∀ s j, word j = timePacketFreeSlots n k q s → l ≤ s) →
      Real.exp (((d : ℝ) * A.commonBound + 1) * (A.test i).path.referenceLog (F.freeNode l) u) *
        ‖iteratedFDeriv ℝ r P.equation (Fin.append (packetRealSourcePath (A.test i) u) x)
          (fun j => (realFrame ((n + k) + q)).vec (word j))‖ ≤ 1) :
    ∀ a, 0 < a → a ≤ d → ∀ word : Fin a → Fin (1 + q),
      let jet := iteratedFDeriv ℝ a (realImplicitPathEquation P (packetRealSourcePath (A.test i)))
        (realTimeUnknownPoint u x) (fun j => (realFrame (1 + q)).vec (word j))
      let K := timeJetChainCount ((n + k) + q) d * (max 1 A.commonBound ^ d * max C 1)
      ‖jet‖ ≤ K * max 1 A.commonBound ∧
        ((∃ e, word e = 0) → ‖jet‖ ≤ K * (mixedClockModulus slow).value u) := by
  let T := A.test i
  let f (l : Fin k) := T.path.referenceLog (F.freeNode l) u
  let w := min A.commonBound (slow.value u)
  let M := max 1 A.commonBound
  let weight : Fin ((n + k) + q) → ℝ := Fin.addCases
    (Fin.addCases (fun _ : Fin n => w) (fun l : Fin k => Real.exp (A.commonBound * f l)))
    (fun _ : Fin q => 1)
  have roomStarted : (T.geometry.room sign band).start < u := by
    simpa only [Complex.ofReal_re] using inside.1
  have pathStarted : T.path.start < u := T.geometry.path_start.trans_lt
    ((T.geometry.common_start sign band) ▸ roomStarted)
  have ordinaryDomain := (T.room_ordinary_range inside).1
  have analytic := realTestPath_analyticAt_of_domains T ordinaryDomain (T.path.ray u pathStarted)
  have floor (l : Fin k) : Real.exp u ≤ f l :=
    smallestClock_le_referenceLog T.path pathStarted ordered (F.freeNode l)
  have freeOrdered : Antitone f :=
    fun _ _ h => ordered (F.freeNode.monotone h)
  have posWeight (j : Fin ((n + k) + q)) : 0 ≤ weight j := by
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · refine Fin.addCases (fun _ => ?_) (fun _ => ?_) l
      · simpa only [weight, Fin.addCases_left] using le_min A.commonBound_positive.le (slow.nonnegative u)
      · simp only [weight, Fin.addCases_left, Fin.addCases_right]
        positivity
    · simp [weight]
  have ordinaryWeight (j : Fin ((n + k) + q)) (nonfree : j ∉ range (timePacketFreeSlots n k q)) :
      weight j ≤ M := by
    refine Fin.addCases (fun l hl => ?_) (fun l _ => ?_) j nonfree
    · refine Fin.addCases (fun l _ => ?_) (fun l hl => ?_) l hl
      · simpa only [weight, Fin.addCases_left] using (min_le_left A.commonBound (slow.value u)).trans
          (le_max_right 1 A.commonBound)
      · exact (hl ⟨l, rfl⟩).elim
    · simpa only [weight, Fin.addCases_right] using le_max_left (1 : ℝ) A.commonBound
  have smallWeight (j : Fin ((n + k) + q)) (ord : j ∈ timePacketOrdinarySlots n k q) :
      weight j ≤ slow.value u := by
    obtain ⟨l, rfl⟩ := ord
    simpa only [weight, Fin.addCases_left, w] using min_le_right A.commonBound (slow.value u)
  have freeWeight (l : Fin k) : weight (timePacketFreeSlots n k q l) ≤ Real.exp (A.commonBound * f l) := by
    change weight (Fin.castAdd q (Fin.natAdd n l)) ≤ _
    simp only [weight, Fin.addCases_left, Fin.addCases_right, le_refl]
  have ownOrdinary (l : Fin n) (r : ℕ) (low : 1 ≤ r) (high : r ≤ d) :
      ‖realJet r (fun t => ((T.ordinary.real_reference t l : ℂ))) u‖ ≤ w :=
    le_min (A.ordinary_jet_bound i l r (high.trans order) u ordinaryDomain
      (T.cut_le_re_of_mem_room inside)) (ordinary l r low high)
  intro a positive high word jet K
  have smooth : ContDiffAt ℝ a (packetRealSourcePath T) u := analytic.contDiffAt
  have equation : ContDiffAt ℝ a P.equation (Fin.append (packetRealSourcePath T u) x) :=
    equationSmooth.of_le (by exact_mod_cast high)
  have coordinates (c : OrderedFinpartition a) (j : Fin c.length) (l : Fin ((n + k) + q)) :
      |(iteratedFDeriv ℝ (c.partSize j) (realTimeIndependentInput (packetRealSourcePath T))
        (realTimeUnknownPoint u x) (fun l => (realFrame (1 + q)).vec (word (c.emb j l)))) l| ≤ weight l :=
    realTimePacketInput_weights A i sign band first inside (high.trans order) w
      (fun r s hs hsa => ownOrdinary r s hs (hsa.trans high)) x _ (c.partSize_pos j) (c.partSize_le j)
      (fun l => word (c.emb j l)) l
  let base := M ^ d * max C 1
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left 1 A.commonBound)
  have hbase : 0 ≤ base := mul_nonneg (pow_nonneg hM _) (zero_le_one.trans (le_max_right C 1))
  have chain := mixedChainCount_le ((n + k) + q) high
  refine ⟨?_, ?_⟩
  · have weighted (r : ℕ) (low : 1 ≤ r) (upto : r ≤ a) (t : Fin r → Fin ((n + k) + q)) :
        (∏ j, weight (t j)) *
          ‖iteratedFDeriv ℝ r P.equation (Fin.append (packetRealSourcePath T u) x)
            (fun j => (realFrame ((n + k) + q)).vec (t j))‖ ≤ base * M :=
      sampledJetWeight_uniform_at_clock t (Nat.succ_le_iff.mp low) (upto.trans high) _ weight f
        freeOrdered u floor (le_max_left 1 A.commonBound) A.commonBound_positive.le
        (norm_nonneg _) posWeight ordinaryWeight freeWeight (bounds r low (upto.trans high) t)
        (decay r low (upto.trans high) t)
    have count := realImplicitPathEquation_jet_le positive word smooth equation weight
      (mul_nonneg hbase hM) coordinates weighted
    change ‖jet‖ ≤ (timeJetChainCount ((n + k) + q) d * base) * M
    rw [mul_assoc]
    exact count.trans (mul_le_mul_of_nonneg_right chain (mul_nonneg hbase hM))
  · rintro ⟨e, time⟩
    have weighted (r : ℕ) (low : 1 ≤ r) (upto : r ≤ a) (t : Fin r → Fin ((n + k) + q))
        (source : ∃ e, t e ∈ range (Fin.castAdd q : Fin (n + k) → Fin ((n + k) + q))) :
        (∏ j, weight (t j)) *
          ‖iteratedFDeriv ℝ r P.equation (Fin.append (packetRealSourcePath T u) x)
            (fun j => (realFrame ((n + k) + q)).vec (t j))‖ ≤
          base * (mixedClockModulus slow).value u := by
      rw [timePacket_sourceSlots] at source
      exact sampledJetWeight_payment_at_clock t (upto.trans high) _ _ source weight f
        freeOrdered u floor slow (le_max_left 1 A.commonBound)
        A.commonBound_positive.le (norm_nonneg _) posWeight ordinaryWeight smallWeight freeWeight
        (bounds r low (upto.trans high) t) (decay r low (upto.trans high) t)
    have factor := mul_nonneg hbase ((mixedClockModulus slow).nonnegative u)
    have count := realImplicitPathEquation_markedJet_le positive word e time smooth equation weight factor
      coordinates weighted
    change ‖jet‖ ≤ (timeJetChainCount ((n + k) + q) d * base) * (mixedClockModulus slow).value u
    rw [mul_assoc]
    exact count.trans (mul_le_mul_of_nonneg_right chain factor)

#print axioms timePacketFreeSlots
#print axioms timeJetChainCount
#print axioms realTimePacket_frameBounds

end Hilbert16.CleanRoom
