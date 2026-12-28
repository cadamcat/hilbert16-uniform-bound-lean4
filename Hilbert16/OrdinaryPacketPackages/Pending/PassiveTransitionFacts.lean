import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Atoms
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.PushFacts
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveJetFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveWordFacts
/-! # Transition estimates of a lifted family -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

/-- Unlifting an extended index recovers the old index of a lifted slot. -/
private theorem passiveUnliftIndex_passiveInputIndex (n q k : ℕ) (i : Fin (n + k)) :
    passiveUnliftIndex n q k (passiveInputIndex n q k i) = some i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [passiveInputIndex, Fin.addCases_left, passiveUnliftIndex]
  · simp only [passiveInputIndex, Fin.addCases_right, passiveUnliftIndex]

/-- A slot that unlifts is the lift of its old index. -/
private theorem passiveInputIndex_of_unliftIndex {n q k : ℕ} (j : Fin ((n + q) + k)) :
    ∀ i, passiveUnliftIndex n q k j = some i → passiveInputIndex n q k i = j := by
  induction j using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left a =>
      intro i h
      simp only [passiveUnliftIndex, Fin.addCases_left, Option.some.injEq] at h
      subst h
      simp only [passiveInputIndex, Fin.addCases_left]
    | right p =>
      intro i h
      simp only [passiveUnliftIndex, Fin.addCases_left, Fin.addCases_right] at h
      cases h
  | right j =>
    intro i h
    simp only [passiveUnliftIndex, Fin.addCases_right, Option.some.injEq] at h
    subst h
    simp only [passiveInputIndex, Fin.addCases_right]

/-- Unlifting inverts lifting of derivative words. -/
private theorem passiveUnliftWord_passiveLiftWord (n q k : ℕ)
    (v : List (ComplexDerivativeSlot (n + k))) :
    passiveUnliftWord n q k (passiveLiftWord n q k v) = some v := by
  simp only [passiveUnliftWord, passiveLiftWord, List.mapM_map]
  have hfun :
      ((fun s : ComplexDerivativeSlot ((n + q) + k) =>
          (passiveUnliftIndex n q k s.1).map fun i => (i, s.2)) ∘
        passiveLiftSlot n q k) = fun s => some s := by
    funext s
    simp only [Function.comp_apply, passiveLiftSlot, passiveUnliftIndex_passiveInputIndex,
      Option.map_some, Prod.mk.eta]
  rw [hfun]
  simpa [List.map_id, Option.pure_def] using
    (List.mapM_pure (m := Option) (l := v) (f := id))

/-- A word that unlifts is the lift of its old word. -/
private theorem passiveLiftWord_of_unliftWord {n q k : ℕ}
    {w : List (ComplexDerivativeSlot ((n + q) + k))}
    {v : List (ComplexDerivativeSlot (n + k))}
    (h : passiveUnliftWord n q k w = some v) :
    passiveLiftWord n q k v = w := by
  induction w generalizing v with
  | nil =>
    simp only [passiveUnliftWord, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp [passiveLiftWord]
  | cons s w ih =>
    rw [passiveUnliftWord, List.mapM_cons] at h
    obtain ⟨t, ht, hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨v', hw, hv⟩ := Option.bind_eq_some_iff.mp hrest
    rw [Option.pure_def, Option.some.injEq] at hv
    subst hv
    have hw' : passiveUnliftWord n q k w = some v' := by
      simpa [passiveUnliftWord] using hw
    have hs : passiveLiftSlot n q k (i, s.2) = s := by
      cases s
      simp [passiveLiftSlot, passiveInputIndex_of_unliftIndex _ _ hi]
    simpa [passiveLiftWord, hs, List.map_cons] using ih hw'

/-- An unlifted working word is an old requested word. -/
private theorem passiveOldDerivative_mem {m n q k : ℕ} {F : FlagSignature m k}
    {b : Space n} {r : Space q} {W : PacketRequest m n k b} {ι : Type}
    {B : ControlledPacketTests F b W ι}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    (L : PassiveFamilyLift r B R)
    {word : List (ComplexDerivativeSlot ((n + q) + k))}
    {v : List (ComplexDerivativeSlot (n + k))}
    (hword : word ∈ (passiveWorkingRequest r R W).derivatives)
    (hv : passiveUnliftWord n q k word = some v) : v ∈ W.derivatives := by
  have hlift : passiveLiftWord n q k v = word := passiveLiftWord_of_unliftWord hv
  have hder : (passiveWorkingRequest r R W).derivatives =
      passivePullWords W.derivatives ∪ R.derivatives := rfl
  rw [hder, Finset.mem_union] at hword
  rcases hword with hpull | hnew
  · rw [passivePullWords, Finset.mem_image] at hpull
    rcases hpull with ⟨v', hv', hv'lift⟩
    have hv'v : v' = v := by
      apply Option.some_injective
      rw [← passiveUnliftWord_passiveLiftWord (n := n) (q := q) (k := k), hv'lift, hv]
    exact hv'v ▸ hv'
  · exact L.words_le v (hlift ▸ hnew)

/-- A pulled jet is the old jet on an unlifted word and `0` on a passive word,
so a positive right side bounds it once it bounds every old jet. -/
private theorem norm_passiveLiftedJet_le {n q k : ℕ}
    (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    (word : List (ComplexDerivativeSlot ((n + q) + k))) (z : ℂ) {K rhs : ℝ}
    (hK : 0 < K)
    (hold : ∀ v, passiveUnliftWord n q k word = some v → ‖J v z‖ ≤ K * Real.exp rhs) :
    ‖passiveLiftedJet n q k J word z‖ ≤ K * Real.exp rhs := by
  cases hv : passiveUnliftWord n q k word with
  | some v =>
    unfold passiveLiftedJet
    rw [hv]
    exact hold v hv
  | none =>
    unfold passiveLiftedJet
    rw [hv, norm_zero]
    exact (mul_pos hK (Real.exp_pos rhs)).le

/-- The lifted jets of old transition, background-transition and
background-label-transition evaluations satisfy the old estimates for every
word of the working request (old words: the old estimate; passive words: the
lifted jet is `0` and the right side is positive), and the zero child of a
background tree is the next band's background along every word (lifted words:
old `zero_child`; passive words: both sides `0`).
Source: 03-separation.tex:132–147; 04-calculus.tex:101–109,141–158,1089–1144. -/
theorem passiveTransitionFacts {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}
    {b : Space n} {r : Space q} {P : RealPacketField Tag F n b} {W : PacketRequest m n k b}
    {ι : Type} {B : ControlledPacketTests F b W ι}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i)) :
    PassiveTransitionFacts L E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t H K T hK i word hword z hz
    refine norm_passiveLiftedJet_le (T.evaluation i).jet word z hK ?_
    intro v hv
    exact T.estimate i v (passiveOldDerivative_mem L hword hv) z
      ⟨hz.1, (sub_le_sub_right (L.lift i).anchor_eq.le W.backstep).trans hz.2.1, hz.2.2⟩
  · intro l sign j M H K T hK i word hword z hz
    refine norm_passiveLiftedJet_le (T.evaluation i).jet word z hK ?_
    intro v hv
    exact T.estimate i v (passiveOldDerivative_mem L hword hv) z
      ⟨hz.1, (sub_le_sub_right (L.lift i).anchor_eq.le W.backstep).trans hz.2.1, hz.2.2⟩
  · intro l sign j M H K T i hband word hword z hz
    have hraw : ((L.evaluation E i).backgroundRaw l sign (PacketLabel.child j 0 0)).jet =
        passiveLiftedJet n q k
          ((E i).backgroundRaw l sign (PacketLabel.child j 0 0)).jet := rfl
    have hback : ((L.evaluation E i).background sign ⟨j.val + 1, hband⟩ l).jet =
        passiveLiftedJet n q k
          ((E i).background sign ⟨j.val + 1, hband⟩ l).jet := rfl
    cases hv : passiveUnliftWord n q k word with
    | some v =>
      have hvmem : v ∈ W.derivatives := passiveOldDerivative_mem L hword hv
      have hL : ((L.evaluation E i).backgroundRaw l sign (PacketLabel.child j 0 0)).jet word z =
          ((E i).backgroundRaw l sign (PacketLabel.child j 0 0)).jet v z := by
        rw [hraw]
        unfold passiveLiftedJet
        rw [hv]
      have hR : ((L.evaluation E i).background sign ⟨j.val + 1, hband⟩ l).jet word z =
          ((E i).background sign ⟨j.val + 1, hband⟩ l).jet v z := by
        rw [hback]
        unfold passiveLiftedJet
        rw [hv]
      rw [hL, hR]
      exact T.zero_child i hband v hvmem z
        ⟨hz.1, (sub_le_sub_right (L.lift i).anchor_eq.le W.backstep).trans hz.2.1, hz.2.2⟩
    | none =>
      rw [hraw, hback]
      unfold passiveLiftedJet
      rw [hv]
  · intro l sign j α M H K T hK i word hword z hz
    refine norm_passiveLiftedJet_le (T.evaluation i).jet word z hK ?_
    intro v hv
    exact T.estimate i v (passiveOldDerivative_mem L hword hv) z
      ⟨hz.1, (sub_le_sub_right (L.lift i).anchor_eq.le W.backstep).trans hz.2.1, hz.2.2⟩

end Hilbert16.OrdinaryPacketPackages
