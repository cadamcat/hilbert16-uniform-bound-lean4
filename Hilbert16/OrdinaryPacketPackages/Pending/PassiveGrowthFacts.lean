import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.DifferentiatedData
import Hilbert16.OrdinaryPacketPackages.Passive.Atoms
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.PushFacts
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Words
/-! # Growth and join bounds of a lifted family -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

section

variable {m n q k : ℕ} {F : FlagSignature m k} {b : Space n} {r : Space q}
  {W : PacketRequest m n k b} {ι : Type} {B : ControlledPacketTests F b W ι}
  {R : PacketRequest m (n + q) k (Fin.append b r)}

/-- Unlifting undoes the index map that skips the passive ordinary inputs. -/
private theorem passiveUnliftIndex_passiveInputIndex (i : Fin (n + k)) :
    passiveUnliftIndex n q k (passiveInputIndex n q k i) = some i := by
  induction i using Fin.addCases with
  | left j =>
    simp only [passiveInputIndex, passiveUnliftIndex, Fin.addCases_left]
  | right j =>
    simp only [passiveInputIndex, passiveUnliftIndex, Fin.addCases_right]

/-- A non-passive extended index is the image of its unlifted old index. -/
private theorem passiveInputIndex_of_unlift {idx : Fin ((n + q) + k)} {i : Fin (n + k)}
    (h : passiveUnliftIndex n q k idx = some i) :
    passiveInputIndex n q k i = idx := by
  induction idx using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left jo =>
      simp only [passiveUnliftIndex, Fin.addCases_left] at h
      obtain rfl := (Option.some_inj.mp h).symm
      simp only [passiveInputIndex, Fin.addCases_left]
    | right jp =>
      simp only [passiveUnliftIndex, Fin.addCases_left, Fin.addCases_right] at h
      cases h
  | right jf =>
    simp only [passiveUnliftIndex, Fin.addCases_right] at h
    obtain rfl := (Option.some_inj.mp h).symm
    simp only [passiveInputIndex, Fin.addCases_right]

/-- One old slot, read on the extended inputs, unlifts to itself. -/
private theorem passiveSlot_unlift (s : ComplexDerivativeSlot (n + k)) :
    (passiveUnliftIndex n q k (passiveLiftSlot n q k s).1).map
        (fun i => (i, (passiveLiftSlot n q k s).2)) = some s := by
  rcases s with ⟨j, ι⟩
  simp [passiveLiftSlot, passiveUnliftIndex_passiveInputIndex, Option.map_some]

/-- Lifting a word and unlifting it recovers the word. -/
private theorem passiveUnliftWord_passiveLiftWord (v : List (ComplexDerivativeSlot (n + k))) :
    passiveUnliftWord n q k (passiveLiftWord n q k v) = some v := by
  induction v with
  | nil =>
    simp [passiveUnliftWord, passiveLiftWord, Option.pure_def]
  | cons s v ih =>
    simp only [passiveUnliftWord, passiveLiftWord] at ih
    rw [List.mapM_map] at ih
    simp [passiveUnliftWord, passiveLiftWord, List.map_cons, List.mapM_cons, passiveSlot_unlift s,
      ih, Option.pure_def]

/-- Unlifting determines the word: a successful unlift is a section of lifting. -/
private theorem passiveLiftWord_of_unlift {w : List (ComplexDerivativeSlot ((n + q) + k))}
    {v : List (ComplexDerivativeSlot (n + k))} (h : passiveUnliftWord n q k w = some v) :
    passiveLiftWord n q k v = w := by
  induction w generalizing v with
  | nil =>
    simp only [passiveUnliftWord, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp [passiveLiftWord]
  | cons s w ih =>
    cases hs : (passiveUnliftIndex n q k s.1).map (fun i => (i, s.2)) with
    | none =>
      simp [passiveUnliftWord, List.mapM_cons, hs] at h
    | some s' =>
      cases hw : passiveUnliftWord n q k w with
      | none =>
        simp only [passiveUnliftWord] at hw
        simp [passiveUnliftWord, List.mapM_cons, hs, hw] at h
      | some v' =>
        simp only [passiveUnliftWord] at hw
        have hv : v = s' :: v' := by
          have hcons : passiveUnliftWord n q k (s :: w) = some (s' :: v') := by
            simp [passiveUnliftWord, List.mapM_cons, hs, hw, Option.pure_def]
          exact (Option.some_inj.mp (hcons.symm.trans h)).symm
        subst hv
        have ihw : passiveLiftWord n q k v' = w := ih hw
        have htail : List.map (passiveLiftSlot n q k) v' = w := by
          simpa [passiveLiftWord] using ihw
        simp only [passiveLiftWord, List.map_cons, htail]
        rcases s with ⟨j, ιs⟩
        cases hij : passiveUnliftIndex n q k j with
        | none =>
          simp [hij] at hs
        | some i =>
          simp only [hij, Option.map_some, Option.some.injEq] at hs
          subst hs
          simp [passiveLiftSlot, passiveInputIndex_of_unlift hij]

private theorem working_derivatives (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b) :
    (passiveWorkingRequest r R W).derivatives =
      passivePullWords W.derivatives ∪ R.derivatives := rfl

/-- `logPlusNorm` vanishes at `0`, since `‖0‖ ≤ 1`. -/
private theorem logPlusNorm_zero : logPlusNorm (0 : ℂ) = 0 := by
  unfold logPlusNorm
  rw [norm_zero, max_eq_left (zero_le_one : (0 : ℝ) ≤ 1), Real.log_one]

/-- The empty word has no passive slot, so its lifted jet is the old jet. -/
private theorem passiveLiftedJet_nil (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ) (z : ℂ) :
    passiveLiftedJet n q k J [] z = J [] z := by
  have h : passiveUnliftWord n q k ([] : List (ComplexDerivativeSlot ((n + q) + k))) =
      some ([] : List (ComplexDerivativeSlot (n + k))) := by
    simp [passiveUnliftWord, Option.pure_def]
  unfold passiveLiftedJet
  rw [h]

/-- A requested word of the working request is either the lift of an old requested
word, with the same jet, or it meets a passive slot, the jet vanishes, and the
empty word is requested (sublist closure of `R` and `words_le`). -/
private theorem passiveWorking_jet_dichotomy (L : PassiveFamilyLift r B R)
    (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    {word : List (ComplexDerivativeSlot ((n + q) + k))}
    (hw : word ∈ (passiveWorkingRequest r R W).derivatives) (z : ℂ) :
    (∃ v, v ∈ W.derivatives ∧ passiveLiftedJet n q k J word z = J v z) ∨
      passiveLiftedJet n q k J word z = 0 ∧ [] ∈ W.derivatives := by
  rcases Finset.mem_union.mp ((working_derivatives r R W) ▸ hw) with hpull | hR
  · obtain ⟨v, hv, rfl⟩ :=
      Finset.mem_image.mp (show word ∈ W.derivatives.image (passiveLiftWord n q k) from hpull)
    refine Or.inl ⟨v, hv, ?_⟩
    have hU := passiveUnliftWord_passiveLiftWord (n := n) (q := q) (k := k) v
    unfold passiveLiftedJet
    rw [hU]
  · cases hU : passiveUnliftWord n q k word with
    | some v =>
      have hlift : passiveLiftWord n q k v = word := passiveLiftWord_of_unlift hU
      refine Or.inl ⟨v, L.words_le v (hlift.symm ▸ hR), ?_⟩
      unfold passiveLiftedJet
      rw [hU]
    | none =>
      have hnilR : ([] : List (ComplexDerivativeSlot ((n + q) + k))) ∈ R.derivatives :=
        R.derivatives_sublist word hR [] (List.nil_sublist word)
      refine Or.inr ⟨?_, L.words_le [] hnilR⟩
      unfold passiveLiftedJet
      rw [hU]

private theorem logPlusNorm_passiveLiftedJet_le (L : PassiveFamilyLift r B R)
    (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    {word : List (ComplexDerivativeSlot ((n + q) + k))}
    (hw : word ∈ (passiveWorkingRequest r R W).derivatives) (z : ℂ) {C : ℝ}
    (hJ : ∀ v, v ∈ W.derivatives → logPlusNorm (J v z) ≤ C) :
    logPlusNorm (passiveLiftedJet n q k J word z) ≤ C := by
  rcases passiveWorking_jet_dichotomy L J hw z with ⟨v, hv, hj⟩ | ⟨hj, hempty⟩
  · rw [hj]
    exact hJ v hv
  · rw [hj, logPlusNorm_zero]
    exact (logPlusNorm_nonneg (J [] z)).trans (hJ [] hempty)

private theorem norm_passiveLiftedJet_le (L : PassiveFamilyLift r B R)
    (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    {word : List (ComplexDerivativeSlot ((n + q) + k))}
    (hw : word ∈ (passiveWorkingRequest r R W).derivatives) (z : ℂ) {K : ℝ}
    (hK : ∀ v, v ∈ W.derivatives → ‖J v z‖ ≤ K) :
    ‖passiveLiftedJet n q k J word z‖ ≤ K := by
  rcases passiveWorking_jet_dichotomy L J hw z with ⟨v, hv, hj⟩ | ⟨hj, hempty⟩
  · rw [hj]
    exact hK v hv
  · rw [hj, norm_zero]
    exact (norm_nonneg (J [] z)).trans (hK [] hempty)

end

/-- The growth, background-jet, safe-column and join fields of the old uniform
bounds hold for the lifted family and evaluations with the same constants:
along a lifted word the lifted jet is the old jet of an old requested word;
along a word with a passive slot it is `0` and the right side is at least the
old bound's left side at the empty word (`logPlusNorm_nonneg`, norms), which
is requested since requests are sublist-closed.
Source: 03-separation.tex:91–172; 04-calculus.tex:90–158,1089–1144. -/
theorem passiveGrowthFacts {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n}
    {r : Space q} {P : RealPacketField Tag F n b} {W : PacketRequest m n k b} {ι : Type}
    {B : ControlledPacketTests F b W ι} {R : PacketRequest m (n + q) k (Fin.append b r)}
    (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (U : UniformPacketBounds B E) : PassiveGrowthFacts L E U :=
  { raw_growth := by
      intro i sign j α word hw z hz
      exact logPlusNorm_passiveLiftedJet_le L ((E i).raw sign ⟨j.castSucc, α⟩).jet hw z
        fun v hv => U.raw_growth i sign j α v hv z
          ⟨⟨hz.1.1, (sub_le_sub_right (L.lift i).anchor_eq.le W.backstep).trans hz.1.2.1, hz.1.2.2⟩, hz.2⟩
    side_growth := by
      intro i sign j α word hw z hz hd
      exact logPlusNorm_passiveLiftedJet_le L ((E i).raw sign ⟨j.castSucc, α⟩).jet hw z
        fun v hv => U.side_growth i sign j α v hv z
          ⟨hz.1, (sub_le_sub_right (L.lift i).anchor_eq.le W.backstep).trans hz.2.1, hz.2.2⟩ hd
    background_raw_growth := by
      intro i sign j α l hl word hw z hz hr hd
      exact logPlusNorm_passiveLiftedJet_le L
        ((E i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet hw z
        fun v hv => U.background_raw_growth i sign j α l hl v hv z hz
          ⟨(sub_le_sub_right (L.lift i).anchor_eq.le W.backstep).trans hr.1, hr.2⟩ hd
    background_raw_side := by
      intro i sign j α l hl word hw z hz hr hd
      exact logPlusNorm_passiveLiftedJet_le L
        ((E i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet hw z
        fun v hv => U.background_raw_side i sign j α l hl v hv z hz
          ⟨(sub_le_sub_right (L.lift i).anchor_eq.le W.backstep).trans hr.1, hr.2⟩ hd
    background_jets := by
      obtain ⟨K, hK⟩ := U.background_jets
      refine ⟨K, ?_⟩
      intro i sign j l word hw z hz hr
      exact norm_passiveLiftedJet_le L ((E i).background sign j l).jet hw z
        fun v hv => hK i sign j l v hv z hz hr
    safe_columns := by
      intro i a ha hready
      obtain ⟨u, hu, hcol⟩ := U.safe_columns i a ha hready
      refine ⟨u, hu, ?_⟩
      refine
        { growth := ?_
          entering := ?_
          background_growth := ?_
          background_entering := ?_ }
      · intro sign j α word hw z hz hre hr hd
        exact logPlusNorm_passiveLiftedJet_le L ((E i).raw sign ⟨j.castSucc, α⟩).jet hw z
          fun v hv => hcol.growth sign j α v hv z hz hre
            ⟨(sub_le_sub_right (L.lift i).anchor_eq.le W.backstep).trans hr.1, hr.2⟩ hd
      · intro sign j hj α hex word hw z hzc hzd hr hd hwin
        exact logPlusNorm_passiveLiftedJet_le L ((E i).raw sign ⟨j.castSucc, α⟩).jet hw z
          fun v hv => hcol.entering sign j hj α hex v hv z hzc hzd
            ⟨(sub_le_sub_right (L.lift i).anchor_eq.le W.backstep).trans hr.1, hr.2⟩ hd hwin
      · intro sign j α l hl word hw z hz hre hr hd
        exact logPlusNorm_passiveLiftedJet_le L
          ((E i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet hw z
          fun v hv => hcol.background_growth sign j α l hl v hv z hz hre
            ⟨(sub_le_sub_right (L.lift i).anchor_eq.le W.backstep).trans hr.1, hr.2⟩ hd
      · intro sign j hj α l hl hex word hw z hzc hzd hr hd hwin
        exact logPlusNorm_passiveLiftedJet_le L
          ((E i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet hw z
          fun v hv => hcol.background_entering sign j hj α l hl hex v hv z hzc hzd
            ⟨(sub_le_sub_right (L.lift i).anchor_eq.le W.backstep).trans hr.1, hr.2⟩ hd hwin
    background_join := by
      intro i sign j h l z hz hr
      have hjet : ∀ (j' : Fin m) (l : Fin m),
          ((L.evaluation E i).background sign j' l).jet [] z =
            passiveLiftedJet n q k ((E i).background sign j' l).jet [] z := by
        intro j' l
        rfl
      rw [hjet j l, hjet ⟨j.val + 1, h⟩ l, passiveLiftedJet_nil _ z, passiveLiftedJet_nil _ z]
      exact U.background_join i sign j h l z hz hr
    background_fringe := by
      intro i sign j h l z hz hr
      have hjet : ∀ (j' : Fin m) (l : Fin m),
          ((L.evaluation E i).background sign j' l).jet [] z =
            passiveLiftedJet n q k ((E i).background sign j' l).jet [] z := by
        intro j' l
        rfl
      rw [hjet j l, hjet ⟨j.val + 1, h⟩ l, passiveLiftedJet_nil _ z, passiveLiftedJet_nil _ z]
      exact U.background_fringe i sign j h l z hz hr }

end Hilbert16.OrdinaryPacketPackages
