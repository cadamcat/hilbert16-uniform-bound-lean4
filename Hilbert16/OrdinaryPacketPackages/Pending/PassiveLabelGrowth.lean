import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.DifferentiatedData
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.OrdinaryPacketPackages.Passive.Atoms
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.PushFacts
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveJetFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveSourceFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveWordFacts
/-! # Label growth of a lifted family -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

private theorem option_mapM_cons_some {α β : Type} {f : α → Option β} {a : α}
    {l : List α} {b : List β} :
    (a :: l).mapM f = some b ↔
      ∃ x xs, f a = some x ∧ l.mapM f = some xs ∧ b = x :: xs := by
  constructor
  · intro h
    cases hx : f a with
    | none =>
      simp [List.mapM_cons, hx] at h
    | some x =>
      cases hxs : l.mapM f with
      | none =>
        simp [List.mapM_cons, hx, hxs] at h
      | some xs =>
        have hb : (a :: l).mapM f = some (x :: xs) := by
          simp [List.mapM_cons, hx, hxs]
        rw [hb] at h
        cases h
        exact ⟨x, xs, rfl, rfl, rfl⟩
  · rintro ⟨x, xs, hx, hxs, rfl⟩
    simp [List.mapM_cons, hx, hxs]

private theorem passiveUnliftIndex_lift (n q k : ℕ) (i : Fin (n + k)) :
    passiveUnliftIndex n q k (passiveInputIndex n q k i) = some i := by
  induction i using Fin.addCases with
  | left j =>
    simp only [passiveInputIndex, passiveUnliftIndex, Fin.addCases_left]
  | right j =>
    simp only [passiveInputIndex, passiveUnliftIndex, Fin.addCases_right]

private theorem passiveInputIndex_unlift (n q k : ℕ) {t : Fin ((n + q) + k)}
    {i : Fin (n + k)} (h : passiveUnliftIndex n q k t = some i) :
    passiveInputIndex n q k i = t := by
  induction t using Fin.addCases with
  | left u =>
    induction u using Fin.addCases with
    | left j =>
      simp only [passiveUnliftIndex, Fin.addCases_left] at h
      cases h
      simp only [passiveInputIndex, Fin.addCases_left]
    | right j =>
      simp only [passiveUnliftIndex, Fin.addCases_left, Fin.addCases_right] at h
      cases h
  | right j =>
    simp only [passiveUnliftIndex, Fin.addCases_right] at h
    cases h
    simp only [passiveInputIndex, Fin.addCases_right]

private def passiveUnliftSlot (n q k : ℕ) (s : ComplexDerivativeSlot ((n + q) + k)) :
    Option (ComplexDerivativeSlot (n + k)) :=
  (passiveUnliftIndex n q k s.1).map fun i => (i, s.2)

private theorem passiveUnliftWord_eq (n q k : ℕ)
    (w : List (ComplexDerivativeSlot ((n + q) + k))) :
    passiveUnliftWord n q k w = w.mapM (passiveUnliftSlot n q k) := rfl

private theorem passiveUnliftSlot_lift (n q k : ℕ) (s : ComplexDerivativeSlot (n + k)) :
    passiveUnliftSlot n q k (passiveLiftSlot n q k s) = some s := by
  obtain ⟨i, ι⟩ := s
  simp only [passiveUnliftSlot, passiveLiftSlot, passiveUnliftIndex_lift, Option.map_some]

private theorem passiveLiftSlot_of_unlift (n q k : ℕ)
    {s : ComplexDerivativeSlot ((n + q) + k)} {t : ComplexDerivativeSlot (n + k)}
    (h : passiveUnliftSlot n q k s = some t) : passiveLiftSlot n q k t = s := by
  obtain ⟨idx, ι⟩ := s
  simp only [passiveUnliftSlot, Option.map_eq_some_iff] at h
  obtain ⟨i, hi, ht⟩ := h
  have hidx : passiveInputIndex n q k i = idx := passiveInputIndex_unlift n q k hi
  subst ht
  simp [passiveLiftSlot, hidx]

private theorem passiveUnliftWord_lift (n q k : ℕ)
    (v : List (ComplexDerivativeSlot (n + k))) :
    passiveUnliftWord n q k (passiveLiftWord n q k v) = some v := by
  rw [passiveUnliftWord_eq, passiveLiftWord]
  induction v with
  | nil => simp
  | cons s v ih =>
    simp [List.map_cons, List.mapM_cons, passiveUnliftSlot_lift, ih]

private theorem passiveLiftWord_of_unlift (n q k : ℕ)
    {w : List (ComplexDerivativeSlot ((n + q) + k))}
    {v : List (ComplexDerivativeSlot (n + k))}
    (h : passiveUnliftWord n q k w = some v) : passiveLiftWord n q k v = w := by
  rw [passiveUnliftWord_eq] at h
  induction w generalizing v with
  | nil =>
    simp at h
    cases h
    simp [passiveLiftWord]
  | cons s w ih =>
    obtain ⟨t, vs, ht, hvs, rfl⟩ := option_mapM_cons_some.1 h
    change passiveLiftSlot n q k t :: passiveLiftWord n q k vs = s :: w
    rw [passiveLiftSlot_of_unlift n q k ht, ih hvs]

private theorem mem_passivePushWords (n q k : ℕ)
    {S : Finset (List (ComplexDerivativeSlot ((n + q) + k)))}
    {v : List (ComplexDerivativeSlot (n + k))} :
    v ∈ passivePushWords S ↔ passiveLiftWord n q k v ∈ S := by
  rw [passivePushWords, Finset.mem_filter, mem_wordsUpTo]
  constructor
  · exact fun h => h.2
  · intro hv
    refine ⟨?_, hv⟩
    simpa [passiveLiftWord, List.length_map] using length_le_maxLength hv

private theorem logPlusNorm_zero : logPlusNorm (0 : ℂ) = 0 := by
  unfold logPlusNorm
  rw [norm_zero, max_eq_left (zero_le_one : (0 : ℝ) ≤ 1), Real.log_one]

/-- A lifted jet is the old jet along the unlifted word. Along a passive slot it
is `0`, and the right side is at least the old bound at the empty word. -/
private theorem passiveLiftedJet_growth (n q k : ℕ)
    {S : Finset (List (ComplexDerivativeSlot ((n + q) + k)))} (hS : SublistClosed S)
    (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    {word : List (ComplexDerivativeSlot ((n + q) + k))} (hw : word ∈ S) {z : ℂ} {rhs : ℝ}
    (hold : ∀ v, v ∈ passivePushWords S → logPlusNorm (J v z) ≤ rhs) :
    logPlusNorm (passiveLiftedJet n q k J word z) ≤ rhs := by
  cases huv : passiveUnliftWord n q k word with
  | some v =>
    have hvw : passiveLiftWord n q k v = word := passiveLiftWord_of_unlift n q k huv
    have hpush : v ∈ passivePushWords S :=
      (mem_passivePushWords n q k).2 (by simpa [hvw] using hw)
    have hjet : passiveLiftedJet n q k J word z = J v z := by
      simp [passiveLiftedJet, huv]
    rw [hjet]
    exact hold v hpush
  | none =>
    have hempty : ([] : List (ComplexDerivativeSlot ((n + q) + k))) ∈ S :=
      hS word hw [] (List.nil_sublist word)
    have hpush : ([] : List (ComplexDerivativeSlot (n + k))) ∈ passivePushWords S :=
      (mem_passivePushWords n q k).2 (by simpa [passiveLiftWord] using hempty)
    have hnn : 0 ≤ rhs := (logPlusNorm_nonneg (J [] z)).trans (hold [] hpush)
    have hjet : passiveLiftedJet n q k J word z = 0 := by
      simp [passiveLiftedJet, huv]
    rw [hjet, logPlusNorm_zero]
    exact hnn

/-- Request-level growth of the labels of the push of `Lr` on an old family
gives growth of the labels of `Lr` on a passive family lift at the same
constant and threshold: labels and uses of `Lr` are those of its push; a lifted
word `passiveLiftWord v ∈ Lr.derivatives` has `v` in the pushed words
(`passiveWordFacts`) and its lifted jet is the old jet along `v`; along a word
with a passive slot the lifted jet is `0` and the right side is at least the
old bound's left side at the empty word (`[] ∈ Lr.derivatives` by sublist
closure, `[]` is passive-free), so at least `0` (`logPlusNorm_nonneg`).
Source: 03-separation.tex:93–103; 04-calculus.tex:288–304,1089–1144. -/
theorem passiveLiftLabelGrowth {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}
    {b : Space n} {r : Space q} {P : RealPacketField Tag F n b} {W : PacketRequest m n k b}
    {ι : Type} {B : ControlledPacketTests F b W ι}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    (L : PassiveFamilyLift r B R) (E : ∀ i, PacketEvaluation P.core (B.test i))
    (Lr : PacketRequest m (n + q) k (Fin.append b r)) {K : ℝ}
    (h : PacketLabelGrowth B E (passivePushRequest r Lr) K) :
    PacketLabelGrowth L.family (L.evaluation E) Lr K := by
  obtain ⟨H, expr, bound⟩ := h
  have floor (i : ι) : (B.test i).workingAnchor - W.backstep ≤
      (L.family.test i).workingAnchor - (passiveWorkingRequest r R W).backstep :=
    sub_le_sub_right (L.lift i).anchor_eq.le W.backstep
  refine ⟨H, expr, ?_, ?_, ?_, ?_⟩
  · intro i sign j α word hw z hz
    exact passiveLiftedJet_growth n q k Lr.derivatives_sublist
      ((E i).raw sign ⟨j.castSucc, α⟩).jet hw fun v hv =>
        bound.raw_growth i sign j α v hv z
          ⟨⟨hz.1.1, (floor i).trans hz.1.2.1, hz.1.2.2⟩, hz.2⟩
  · intro i sign j α word hw z hz needed
    exact passiveLiftedJet_growth n q k Lr.derivatives_sublist
      ((E i).raw sign ⟨j.castSucc, α⟩).jet hw fun v hv =>
        bound.side_growth i sign j α v hv z ⟨hz.1, (floor i).trans hz.2.1, hz.2.2⟩ needed
  · intro i sign j α l hl word hw z hz window needed
    exact passiveLiftedJet_growth n q k Lr.derivatives_sublist
      ((E i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet hw fun v hv =>
        bound.background_raw_growth i sign j α l hl v hv z hz
          ⟨(floor i).trans window.1, window.2⟩ needed
  · intro i sign j α l hl word hw z hz window needed
    exact passiveLiftedJet_growth n q k Lr.derivatives_sublist
      ((E i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet hw fun v hv =>
        bound.background_raw_side i sign j α l hl v hv z hz
          ⟨(floor i).trans window.1, window.2⟩ needed

end Hilbert16.OrdinaryPacketPackages
