import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Atoms
import Hilbert16.OrdinaryPacketPackages.Passive.Bounds
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.PushFacts
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveSourceFacts
/-! # Differentiated losses of a lifted family -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

/-- Numerical source losses retain the actual old index, activity, cost,
precision and join data under a passive lift. The normalization jets are
lifted old jets; passive derivative words vanish.
Source: 03-separation.tex:187–204; 04-calculus.tex:101–127,407–489,1089–1144. -/
private theorem passiveLiftedJet_logPlusNorm_le
    {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n} {r : Space q}
    {P : RealPacketField Tag F n b} {W : PacketRequest m n k b} {ι : Type}
    {B : ControlledPacketTests F b W ι} {R : PacketRequest m (n + q) k (Fin.append b r)}
    (L : PassiveFamilyLift r B R) (word : List (ComplexDerivativeSlot ((n + q) + k)))
    (hw : word ∈ (passiveWorkingRequest r R W).derivatives)
    (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ) (z : ℂ) (X : ℝ)
    (hX : 0 ≤ X) (hOld : ∀ v, v ∈ W.derivatives → logPlusNorm (J v z) ≤ X) :
    logPlusNorm (passiveLiftedJet n q k J word z) ≤ X := by
  have hword := (passiveSourceFacts P q r).words L word hw
  cases hu : passiveUnliftWord n q k word with
  | none => simpa [passiveLiftedJet, hu, logPlusNorm] using hX
  | some v =>
      have hv : v ∈ W.derivatives := by simpa [passiveOldWord, hu] using hword
      simpa [passiveLiftedJet, hu] using hOld v hv

private theorem passiveLossBound_cost {x a b c d : ℝ} (hab : a = b)
    (h : x ≤ c * a + d) : x ≤ c * b + d := by
  simpa [hab] using h

private theorem passiveLoss_logPlusNorm_zero : logPlusNorm (0 : ℂ) = 0 := by
  simp [logPlusNorm]

private theorem passiveLoss_logPlusNorm_nonneg (a : ℂ) : 0 ≤ logPlusNorm a :=
  Real.log_nonneg (le_max_left 1 ‖a‖)

private theorem passiveLoss_cutoffRhs_nonneg {epsilon cost K : ℝ}
    (hcost : 1 ≤ epsilon * cost) (hK : 0 ≤ K) : 0 ≤ epsilon * cost + K :=
  add_nonneg (le_trans zero_le_one hcost) hK

/-- An unlifted word keeps the old jet. A passive word is zero, so its
logarithm is paid by any nonnegative right-hand side. -/
private theorem passiveLoss_liftedJet_le {n q k : ℕ}
    (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    (word : List (ComplexDerivativeSlot ((n + q) + k))) (z : ℂ) {rhs : ℝ}
    (hSome : ∀ v, passiveUnliftWord n q k word = some v → logPlusNorm (J v z) ≤ rhs)
    (hNone : passiveUnliftWord n q k word = none → 0 ≤ rhs) :
    logPlusNorm (passiveLiftedJet n q k J word z) ≤ rhs := by
  cases hu : passiveUnliftWord n q k word with
  | some v => simpa [passiveLiftedJet, hu] using hSome v hu
  | none =>
      have h0 : passiveLiftedJet n q k J word z = 0 := by simp [passiveLiftedJet, hu]
      rw [h0, passiveLoss_logPlusNorm_zero]
      exact hNone hu

private theorem passiveLoss_word_old {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}
    {b : Space n} {r : Space q} {W : PacketRequest m n k b} {ι : Type}
    {B : ControlledPacketTests F b W ι}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    (P : RealPacketField Tag F n b) (L : PassiveFamilyLift r B R)
    {word : List (ComplexDerivativeSlot ((n + q) + k))}
    (hw : word ∈ (passiveWorkingRequest r R W).derivatives)
    {v : List (ComplexDerivativeSlot (n + k))}
    (hv : passiveUnliftWord n q k word = some v) : v ∈ W.derivatives := by
  simpa [passiveOldWord, hv] using (passiveSourceFacts P q r).words L word hw

private theorem passiveLoss_word_nil {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}
    {b : Space n} {r : Space q} {W : PacketRequest m n k b} {ι : Type}
    {B : ControlledPacketTests F b W ι}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    (P : RealPacketField Tag F n b) (L : PassiveFamilyLift r B R)
    {word : List (ComplexDerivativeSlot ((n + q) + k))}
    (hw : word ∈ (passiveWorkingRequest r R W).derivatives)
    (hu : passiveUnliftWord n q k word = none) :
    ([] : List (ComplexDerivativeSlot (n + k))) ∈ W.derivatives := by
  simpa [passiveOldWord, hu] using (passiveSourceFacts P q r).words L word hw

private theorem passiveLoss_term_eq {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}
    {b : Space n} {r : Space q} {P : RealPacketField Tag F n b} {W : PacketRequest m n k b}
    {ι : Type} {B : ControlledPacketTests F b W ι}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (DB : DifferentiatedPacketBounds B E)
    (s : PacketSourceIndex (passiveLiftUniformBounds L E DB.toUniformPacketBounds)) :
    s.term = passiveLiftSource (L.lift s.member) (E s.member)
      (passiveDefectWeight n q k s.word s.direction)
      ((passiveSourceFacts P q r).weight_le s.word s.direction)
      (passiveOldIndex L E DB.toUniformPacketBounds s).term := by
  rfl

private theorem passiveLoss_term_value {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}
    {b : Space n} {r : Space q} {P : RealPacketField Tag F n b} {W : PacketRequest m n k b}
    {ι : Type} {B : ControlledPacketTests F b W ι}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (DB : DifferentiatedPacketBounds B E)
    (s : PacketSourceIndex (passiveLiftUniformBounds L E DB.toUniformPacketBounds)) (z : ℂ) :
    s.term.value z = passiveDefectWeight n q k s.word s.direction *
      (passiveOldIndex L E DB.toUniformPacketBounds s).term.value z := by
  simp [passiveLoss_term_eq L E DB s, passiveLiftSource]

private theorem passiveLoss_term_cost {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}
    {b : Space n} {r : Space q} {P : RealPacketField Tag F n b} {W : PacketRequest m n k b}
    {ι : Type} {B : ControlledPacketTests F b W ι}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (DB : DifferentiatedPacketBounds B E)
    (s : PacketSourceIndex (passiveLiftUniformBounds L E DB.toUniformPacketBounds)) (z : ℂ) :
    s.term.cost z = (passiveOldIndex L E DB.toUniformPacketBounds s).term.cost z := by
  simp [passiveLoss_term_eq L E DB s, passiveLiftSource]

private theorem passiveLoss_term_precision {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}
    {b : Space n} {r : Space q} {P : RealPacketField Tag F n b} {W : PacketRequest m n k b}
    {ι : Type} {B : ControlledPacketTests F b W ι}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (DB : DifferentiatedPacketBounds B E)
    (s : PacketSourceIndex (passiveLiftUniformBounds L E DB.toUniformPacketBounds)) :
    s.term.precision = (passiveOldIndex L E DB.toUniformPacketBounds s).term.precision := by
  simp [passiveLoss_term_eq L E DB s, passiveLiftSource]

private theorem passiveLoss_term_costLower {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}
    {b : Space n} {r : Space q} {P : RealPacketField Tag F n b} {W : PacketRequest m n k b}
    {ι : Type} {B : ControlledPacketTests F b W ι}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (DB : DifferentiatedPacketBounds B E)
    (s : PacketSourceIndex (passiveLiftUniformBounds L E DB.toUniformPacketBounds)) :
    s.term.costLower = (passiveOldIndex L E DB.toUniformPacketBounds s).term.costLower := by
  simp [passiveLoss_term_eq L E DB s, passiveLiftSource]

private theorem passiveLoss_term_mechanism {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}
    {b : Space n} {r : Space q} {P : RealPacketField Tag F n b} {W : PacketRequest m n k b}
    {ι : Type} {B : ControlledPacketTests F b W ι}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (DB : DifferentiatedPacketBounds B E)
    (s : PacketSourceIndex (passiveLiftUniformBounds L E DB.toUniformPacketBounds)) :
    s.term.mechanism = passiveMechanism r
      (passiveOldIndex L E DB.toUniformPacketBounds s).term.mechanism := by
  simp [passiveLoss_term_eq L E DB s, passiveLiftSource]
  rfl

private theorem passiveLoss_joinIndex_eq {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}
    {b : Space n} {r : Space q} {P : RealPacketField Tag F n b} {W : PacketRequest m n k b}
    {ι : Type} {B : ControlledPacketTests F b W ι}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (DB : DifferentiatedPacketBounds B E)
    (s : PacketSourceIndex (passiveLiftUniformBounds L E DB.toUniformPacketBounds)) :
    s.term.mechanism.joinIndex =
      (passiveOldIndex L E DB.toUniformPacketBounds s).term.mechanism.joinIndex := by
  rw [passiveLoss_term_mechanism L E DB s]
  exact (passiveSourceFacts P q r).joinIndex _

private theorem passiveLoss_cutoff_old {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}
    {b : Space n} {r : Space q} {P : RealPacketField Tag F n b} {W : PacketRequest m n k b}
    {ι : Type} {B : ControlledPacketTests F b W ι}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (DB : DifferentiatedPacketBounds B E)
    (s : PacketSourceIndex (passiveLiftUniformBounds L E DB.toUniformPacketBounds))
    {c : P.core.Cutoff} {node : Fin m} {hr : node < s.band}
    {hd : node ∉ Set.range F.freeNode} {hl : ∀ l, l < s.band → F.coefficient node l = 0}
    {cos : Option (Fin m)} {hc : ∀ l, cos = some l → s.band ≤ l}
    (h : s.term.mechanism = SourceMechanism.cutoff (C := passiveCore P q r)
      c node hr hd hl cos hc) :
    (passiveOldIndex L E DB.toUniformPacketBounds s).term.mechanism =
      SourceMechanism.cutoff c node hr hd hl cos hc := by
  apply (passiveSourceFacts P q r).cutoff
    (passiveOldIndex L E DB.toUniformPacketBounds s).term.mechanism c node hr hd hl cos hc
  rw [← passiveLoss_term_mechanism L E DB s]
  exact h

private theorem passiveLoss_mem_old_active {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}
    {b : Space n} {r : Space q} {P : RealPacketField Tag F n b} {W : PacketRequest m n k b}
    {ι : Type} {B : ControlledPacketTests F b W ι}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (DB : DifferentiatedPacketBounds B E)
    (s : PacketSourceIndex (passiveLiftUniformBounds L E DB.toUniformPacketBounds))
    {z : ℂ} (hz : z ∈ s.active) :
    z ∈ (passiveOldIndex L E DB.toUniformPacketBounds s).active := by
  simp only [PacketSourceIndex.active] at hz ⊢
  rcases hz with ⟨hdom, hvalue⟩
  refine ⟨passive_sourceRegion_subset (L.lift s.member) s.atom hdom, ?_⟩
  rw [passiveLoss_term_value L E DB s z] at hvalue
  exact (mul_ne_zero_iff.mp hvalue).2

private theorem passiveLoss_normalization_jet {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}
    {b : Space n} {r : Space q} {P : RealPacketField Tag F n b} {W : PacketRequest m n k b}
    {ι : Type} {B : ControlledPacketTests F b W ι}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (DB : DifferentiatedPacketBounds B E)
    (join_room : ∀ (s : PacketSourceIndex
      (passiveLiftUniformBounds L E DB.toUniformPacketBounds)) j,
      s.term.mechanism.joinIndex = some j →
        DB.joinWeight * (L.family.test s.member).geometry.constant *
            (L.family.test s.member).geometry.epsilon j ≤
          DB.joinReserve * (s.term.precision * s.term.costLower))
    (i : ι) (sign : Bool) (ν : NormalizationRequest m)
    (hν : ν ∈ (passiveWorkingRequest r R W).normalizations)
    (word : List (ComplexDerivativeSlot ((n + q) + k))) (z : ℂ) :
    ((passiveLiftFixedSourceLossData L E DB join_room).normalization i sign ν hν).jet word z =
      passiveLiftedJet n q k ((DB.normalization i sign ν hν).jet) word z := by
  rfl

/- Copy the old source-index/activity/cost/precision/mechanism comparisons.
Build the retained join-room field and fix its normalization data once.
For each positive epsilon reuse the old event's SAME K0,H0 and then K,H.
At H-ready active points transport all ten numerical clauses, including cost_large.
Old jets handle passive-free words; cost_large and K>=0 pay vanished cutoff jets,
and the old empty-word or scale clause pays vanished join and later-factor jets. -/
theorem passiveLossFacts {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n}
    {r : Space q} {P : RealPacketField Tag F n b} {W : PacketRequest m n k b} {ι : Type}
    {B : ControlledPacketTests F b W ι} {R : PacketRequest m (n + q) k (Fin.append b r)}
    (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (DB : DifferentiatedPacketBounds B E) : PassiveLossFacts L E DB := by
  have hjoin : ∀ (s : PacketSourceIndex (passiveLiftUniformBounds L E DB.toUniformPacketBounds)) j,
      s.term.mechanism.joinIndex = some j →
        DB.joinWeight * (L.family.test s.member).geometry.constant *
            (L.family.test s.member).geometry.epsilon j ≤
          DB.joinReserve * (s.term.precision * s.term.costLower) := by
    intro s j hj
    have hj' : (passiveOldIndex L E DB.toUniformPacketBounds s).term.mechanism.joinIndex =
        some j := by simpa [passiveLoss_joinIndex_eq L E DB s] using hj
    rw [passiveLoss_term_precision L E DB s, passiveLoss_term_costLower L E DB s]
    exact DB.join_precision_room (passiveOldIndex L E DB.toUniformPacketBounds s) j hj'
  exact {
    join_precision_room := hjoin
    sourceLossEvent := by
      intro epsilon hε
      rcases DB.sourceLossEvent epsilon hε with ⟨K₀, H₀, hcomp, htail⟩
      refine ⟨K₀, H₀, hcomp, ?_⟩
      intro K H hK₀ hH₀
      rcases htail K H hK₀ hH₀ with ⟨hKnn, hrest⟩
      refine ⟨hKnn, ?_⟩
      intro hcmp
      have hNum := hrest hcmp
      have hLarge (s : PacketSourceIndex (passiveLiftUniformBounds L E DB.toUniformPacketBounds))
          (z : ℂ) (hz : z ∈ s.active)
          (hready : H.Ready (L.family.test s.member).path z.re) :
          1 ≤ epsilon * s.term.cost z := by
        simpa [passiveLoss_term_cost L E DB s z] using
          hNum.cost_large (passiveOldIndex L E DB.toUniformPacketBounds s) z
            (passiveLoss_mem_old_active L E DB s hz) hready
      exact {
        cost_large := hLarge
        cutoff_raw_loss := fun s hnone sign α word hw z hz hready hdemand hdom => by
          let sOld := passiveOldIndex L E DB.toUniformPacketBounds s
          have hnone' : sOld.term.mechanism.joinIndex = none := by
            simpa [passiveLoss_joinIndex_eq L E DB s] using hnone
          have hact := passiveLoss_mem_old_active L E DB s hz
          have hjet : ((L.evaluation E s.member).raw sign α).jet word z =
              passiveLiftedJet n q k ((E s.member).raw sign α).jet word z := rfl
          rw [hjet]
          refine passiveLoss_liftedJet_le _ word z ?_ ?_
          · intro v hv
            rw [passiveLoss_term_cost L E DB s z]
            exact hNum.cutoff_raw_loss sOld hnone' sign α v
              (passiveLoss_word_old P L hw hv) z hact hready hdemand hdom
          · intro _
            exact passiveLoss_cutoffRhs_nonneg (hLarge s z hz hready) hKnn
        cutoff_background_raw_loss := fun s hnone sign j α l hlabel word hw z hz hready hdemand hdom => by
          let sOld := passiveOldIndex L E DB.toUniformPacketBounds s
          have hnone' : sOld.term.mechanism.joinIndex = none := by
            simpa [passiveLoss_joinIndex_eq L E DB s] using hnone
          have hact := passiveLoss_mem_old_active L E DB s hz
          have hjet : ((L.evaluation E s.member).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z =
              passiveLiftedJet n q k
                ((E s.member).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z := rfl
          rw [hjet]
          refine passiveLoss_liftedJet_le _ word z ?_ ?_
          · intro v hv
            rw [passiveLoss_term_cost L E DB s z]
            exact hNum.cutoff_background_raw_loss sOld hnone' sign j α l hlabel v
              (passiveLoss_word_old P L hw hv) z hact hready hdemand hdom
          · intro _
            exact passiveLoss_cutoffRhs_nonneg (hLarge s z hz hready) hKnn
        cutoff_background_loss := fun s hnone l word hw z hz hready => by
          let sOld := passiveOldIndex L E DB.toUniformPacketBounds s
          have hnone' : sOld.term.mechanism.joinIndex = none := by
            simpa [passiveLoss_joinIndex_eq L E DB s] using hnone
          have hact := passiveLoss_mem_old_active L E DB s hz
          have hjet : ((L.evaluation E s.member).background s.sign s.band l).jet word z =
              passiveLiftedJet n q k
                ((E s.member).background s.sign s.band l).jet word z := rfl
          rw [hjet]
          refine passiveLoss_liftedJet_le _ word z ?_ ?_
          · intro v hv
            rw [passiveLoss_term_cost L E DB s z]
            exact hNum.cutoff_background_loss sOld hnone' l v
              (passiveLoss_word_old P L hw hv) z hact hready
          · intro _
            exact passiveLoss_cutoffRhs_nonneg (hLarge s z hz hready) hKnn
        cutoff_rule_loss := fun s c node hr hd hl cos hc hmech word hw z hz hready => by
          let sOld := passiveOldIndex L E DB.toUniformPacketBounds s
          have hmech' := passiveLoss_cutoff_old L E DB s hmech
          have hact := passiveLoss_mem_old_active L E DB s hz
          have hjet : ((L.evaluation E s.member).cutoff c).jet word z =
              passiveLiftedJet n q k ((E s.member).cutoff c).jet word z := rfl
          rw [hjet]
          refine passiveLoss_liftedJet_le _ word z ?_ ?_
          · intro v hv
            rw [passiveLoss_term_cost L E DB s z]
            exact hNum.cutoff_rule_loss sOld c node hr hd hl cos hc hmech' v
              (passiveLoss_word_old P L hw hv) z hact hready
          · intro _
            exact passiveLoss_cutoffRhs_nonneg (hLarge s z hz hready) hKnn
        cutoff_normalization_loss := fun s hnone r hr hband word hw z hz hready => by
          let sOld := passiveOldIndex L E DB.toUniformPacketBounds s
          have hnone' : sOld.term.mechanism.joinIndex = none := by
            simpa [passiveLoss_joinIndex_eq L E DB s] using hnone
          have hact := passiveLoss_mem_old_active L E DB s hz
          rw [passiveLoss_normalization_jet L E DB hjoin s.member s.sign r hr word z]
          refine passiveLoss_liftedJet_le _ word z ?_ ?_
          · intro v hv
            rw [passiveLoss_term_cost L E DB s z]
            exact hNum.cutoff_normalization_loss sOld hnone' r hr hband v
              (passiveLoss_word_old P L hw hv) z hact hready
          · intro _
            exact passiveLoss_cutoffRhs_nonneg (hLarge s z hz hready) hKnn
        cutoff_scale_loss := fun s hnone sign j l hjl z hz hready hroom => by
          let sOld := passiveOldIndex L E DB.toUniformPacketBounds s
          have hnone' : sOld.term.mechanism.joinIndex = none := by
            simpa [passiveLoss_joinIndex_eq L E DB s] using hnone
          rw [passiveLoss_term_cost L E DB s z]
          exact hNum.cutoff_scale_loss sOld hnone' sign j l hjl z
            (passiveLoss_mem_old_active L E DB s hz) hready hroom
        join_normalization_loss := fun s j hsome r hr hband word hw z hz hready hcollar => by
          let sOld := passiveOldIndex L E DB.toUniformPacketBounds s
          have hsome' : sOld.term.mechanism.joinIndex = some j := by
            simpa [passiveLoss_joinIndex_eq L E DB s] using hsome
          have hact := passiveLoss_mem_old_active L E DB s hz
          rw [passiveLoss_normalization_jet L E DB hjoin s.member s.sign r hr word z]
          refine passiveLoss_liftedJet_le _ word z ?_ ?_
          · intro v hv
            exact hNum.join_normalization_loss sOld j hsome' r hr hband v
              (passiveLoss_word_old P L hw hv) z hact hready hcollar
          · intro hu
            have hold := hNum.join_normalization_loss sOld j hsome' r hr hband []
              (passiveLoss_word_nil P L hw hu) z hact hready hcollar
            exact le_trans (passiveLoss_logPlusNorm_nonneg _) hold
        later_join_normalization_loss := fun s j hsome r hr hlt word hw z hz hready hdom => by
          let sOld := passiveOldIndex L E DB.toUniformPacketBounds s
          have hsome' : sOld.term.mechanism.joinIndex = some j := by
            simpa [passiveLoss_joinIndex_eq L E DB s] using hsome
          have hact := passiveLoss_mem_old_active L E DB s hz
          rw [passiveLoss_normalization_jet L E DB hjoin s.member s.sign r hr word z]
          refine passiveLoss_liftedJet_le _ word z ?_ ?_
          · intro v hv
            exact hNum.later_join_normalization_loss sOld j hsome' r hr hlt v
              (passiveLoss_word_old P L hw hv) z hact hready hdom
          · intro hu
            have hold := hNum.later_join_normalization_loss sOld j hsome' r hr hlt []
              (passiveLoss_word_nil P L hw hu) z hact hready hdom
            exact le_trans (passiveLoss_logPlusNorm_nonneg _) hold
        join_factor_loss := fun s j hsome z hz hready => by
          let sOld := passiveOldIndex L E DB.toUniformPacketBounds s
          have hsome' : sOld.term.mechanism.joinIndex = some j := by
            simpa [passiveLoss_joinIndex_eq L E DB s] using hsome
          have hact := passiveLoss_mem_old_active L E DB s hz
          have hJF := hNum.join_factor_loss sOld j hsome' z hact hready
          have pay {sign : Bool} {l : Fin m} (hjl : j < l)
              (hzroom : z ∈ ((L.family.test s.member).geometry.room sign l).domain) :
              0 ≤ epsilon * (L.family.test s.member).path.joinCost j z.re + K := by
            have hscale := hJF.2.2.2 sign l l hjl le_rfl hzroom
            exact le_trans (add_nonneg (abs_nonneg _) (passiveLoss_logPlusNorm_nonneg _)) hscale
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro sign l α hjl hα word hw hzroom hdom
            have hjet : ((L.evaluation E s.member).raw sign ⟨l.castSucc, α⟩).jet word z =
                passiveLiftedJet n q k ((E s.member).raw sign ⟨l.castSucc, α⟩).jet word z := rfl
            rw [hjet]
            refine passiveLoss_liftedJet_le _ word z ?_ ?_
            · intro v hv
              exact hJF.1 sign l α hjl hα v (passiveLoss_word_old P L hw hv) hzroom hdom
            · intro _
              exact pay hjl hzroom
          · intro sign l α l' hjl hlabel word hw hzroom hdemand hdom
            have hjet :
                ((L.evaluation E s.member).backgroundRaw l' sign ⟨l.castSucc, α⟩).jet word z =
                  passiveLiftedJet n q k
                    ((E s.member).backgroundRaw l' sign ⟨l.castSucc, α⟩).jet word z := rfl
            rw [hjet]
            refine passiveLoss_liftedJet_le _ word z ?_ ?_
            · intro v hv
              exact hJF.2.1 sign l α l' hjl hlabel v (passiveLoss_word_old P L hw hv) hzroom hdemand hdom
            · intro _
              exact pay hjl hzroom
          · intro sign l l' hjl word hw hzroom
            have hjet : ((L.evaluation E s.member).background sign l l').jet word z =
                passiveLiftedJet n q k ((E s.member).background sign l l').jet word z := rfl
            rw [hjet]
            refine passiveLoss_liftedJet_le _ word z ?_ ?_
            · intro v hv
              exact hJF.2.2.1 sign l l' hjl v (passiveLoss_word_old P L hw hv) hzroom
            · intro _
              exact pay hjl hzroom
          · intro sign l l' hjl hll hzroom
            exact hJF.2.2.2 sign l l' hjl hll hzroom
      }
    differentiated_background_join := fun i sign j hj l word hw z hz hr => by
      have hjet (band : Fin m) :
          ((L.evaluation E i).background sign band l).jet word z =
            passiveLiftedJet n q k ((E i).background sign band l).jet word z := rfl
      cases hu : passiveUnliftWord n q k word with
      | some v =>
          rw [hjet j, hjet ⟨j.val + 1, hj⟩]
          simp only [passiveLiftedJet, hu]
          exact DB.differentiated_background_join i sign j hj l v
            (passiveLoss_word_old P L hw hu) z hz hr
      | none =>
          rw [hjet j, hjet ⟨j.val + 1, hj⟩]
          simp [passiveLiftedJet, hu, sub_self, norm_zero]
          exact mul_nonneg DB.constant_positive.le (Real.exp_pos _).le
  }

end Hilbert16.OrdinaryPacketPackages
