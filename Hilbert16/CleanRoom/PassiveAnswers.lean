import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PassiveChart
import Hilbert16.CleanRoom.PassiveCoherence
import Hilbert16.CleanRoom.PassiveCut
import Hilbert16.CleanRoom.PassiveEstimates
import Hilbert16.CleanRoom.PassiveJoint
import Hilbert16.CleanRoom.PassiveListCore
import Hilbert16.CleanRoom.PassiveReply
import Hilbert16.CleanRoom.PassiveRooms
import Hilbert16.CleanRoom.PassiveServed
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ProjectedRoom
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # Answers of a list under a passive extension

An answer of the extended list is an old answer with a list request of the extended germ over it: its working list
request keeps the demands of the old members with the pulled old words and the new words, in the room cut from the
new room and the cylinder over the old one. It answers a set of members when the old answer does and the new
request lies over the old one there: its pushed words are old words, its named domains project to named domains and
its room lies in its named neighbourhoods. Initial and later answers project the requests, answer them in the old
list and work over the old answers; when the fits of a later request fail, its room is first cut inside its named
neighbourhoods. The good inputs are read through the projection, and the replies lift.
Source: `03-separation.tex:78–205`; `04-calculus.tex:34–77,95–134,223–241,407–429,1068–1105,1089–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PassiveLaw

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n} {r : Space q}

/-! ### Working lists over old lists -/

/-- The working list request of a list request of the extended germ over an old one, in the room cut from the new
room and the cylinder over the old one. -/
abbrev workingList {v : ℕ} (N : ListRequest m (n + q) k v (Fin.append b r)) (W : ListRequest m n k v b) :
    ListRequest m (n + q) k v (Fin.append b r) :=
  passiveListRequest N W (cutRoom N.controls.ordinary W.controls.ordinary)

/-- A list request of the extended germ lies over an old list request on a set of members: the pushed words of
every member are old words of its old member, its named domains project to named domains of the old member, and
its room lies in its named neighbourhoods. -/
def PassiveOver {v : ℕ} (N : ListRequest m (n + q) k v (Fin.append b r)) (W : ListRequest m n k v b)
    (S : Set (Fin v)) : Prop :=
  ∀ e ∈ S, WordsOver (N.member e) (W.member e) ∧
    (∀ U ∈ (N.member e).ordinaryDomainRequirements,
      passiveOrdinaryProjection (𝕜 := ℂ) n q '' U ∈ (W.member e).ordinaryDomainRequirements) ∧
    RoomInRequirements (N.member e)

/-- A later answer of the old list, at the projection of a later request of the working list, gives a later
working list over it: in the room of the request when its fits hold, and otherwise in a room inside its own and
inside the named neighbourhoods of all members.
Source: `03-separation.tex:91–112,132–147`; `04-calculus.tex:34–77,1089–1144`. -/
theorem passiveLater {v : ℕ} {P : Fin v → RealPacketField Tag F n b}
    {N R : ListRequest m (n + q) k v (Fin.append b r)} {W W₁ : ListRequest m n k v b} {S : Set (Fin v)}
    (over : PassiveOver N W S) (rooms : ∀ e ∈ S, RoomInRequirements (W.member e))
    (hext : ∀ e ∈ S, LaterRequestExtension ((workingList N W).member e) (R.member e))
    (pays : ∀ e ∈ S, PaysFiniteRequest ((projectList R).member e) (W₁.member e) ∧
      LaterRequestExtension (W.member e) (W₁.member e))
    (fits : (∀ e ∈ S, OrdinaryRoomFits (P e).core ((W.member e).withRoom (projectList R).controls.ordinary)
        ((projectList R).member e)) →
      (projectList R).controls.ordinary.larger ⊆ W₁.controls.ordinary.larger ∧
        ∀ e ∈ S, OrdinaryRoomFits (P e).core ((W.member e).withRoom (projectList R).controls.ordinary)
          (W₁.member e)) :
    ∃ N' : ListRequest m (n + q) k v (Fin.append b r), PassiveOver N' W₁ S ∧
      (∀ e ∈ S, PaysFiniteRequest (R.member e) ((workingList N' W₁).member e) ∧
        LaterRequestExtension ((workingList N W).member e) ((workingList N' W₁).member e)) ∧
      ((∀ e ∈ S, OrdinaryRoomFits (passiveCore (P e) q r)
          (((workingList N W).member e).withRoom R.controls.ordinary) (R.member e)) →
        R.controls.ordinary.larger ⊆ (workingList N' W₁).controls.ordinary.larger ∧
        ∀ e ∈ S, OrdinaryRoomFits (passiveCore (P e) q r)
          (((workingList N W).member e).withRoom R.controls.ordinary) ((workingList N' W₁).member e)) := by
  classical
  have step : ∀ Q : OrdinaryRoom (n + q) (Fin.append b r), Q.smaller ⊆ R.controls.ordinary.smaller →
      Q.larger ⊆ R.controls.ordinary.larger →
      (∀ e ∈ S, ∀ U ∈ (R.member e).ordinaryDomainRequirements,
        U ∈ 𝓝 (Hilbert16.Blueprint.complexify (Fin.append b r)) → closure Q.larger ⊆ U) →
      PassiveOver (⟨R.controls.withRoom Q, R.items⟩ : ListRequest m (n + q) k v (Fin.append b r)) W₁ S ∧
      ∀ e ∈ S, PaysFiniteRequest (R.member e)
          ((workingList (⟨R.controls.withRoom Q, R.items⟩ : ListRequest m (n + q) k v (Fin.append b r)) W₁).member e) ∧
        LaterRequestExtension ((workingList N W).member e)
          ((workingList (⟨R.controls.withRoom Q, R.items⟩ : ListRequest m (n + q) k v (Fin.append b r)) W₁).member e) := by
    intro Q hQs hQl hQ
    refine ⟨fun e he => ⟨(pays e he).1.refines.2.2.1, fun U hU => ?_, hQ e he⟩, fun e he => ⟨?_, ?_⟩⟩
    · exact (pays e he).1.refines.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (List.mem_map.mpr ⟨U, hU, rfl⟩)
    · exact pays_working (Q := R.member e) (N := (R.controls.withRoom Q).withItems (R.items e))
        (W := W₁.member e) (O := cutRoom Q W₁.controls.ordinary) (pays e he).1 subset_rfl (fun U hU => hU)
        (fun x hx => hQs hx.1) (fun x hx => hQl hx.1)
    · obtain ⟨⟨-, -, hd, -, -, -, -, -, -, -, -, hs, hl, hreq⟩, -⟩ := hext e he
      exact later_roomRequest (N := N.member e) (N' := (R.controls.withRoom Q).withItems (R.items e))
        (W := W.member e) (W' := W₁.member e) (O := cutRoom N.controls.ordinary W.controls.ordinary)
        (O' := cutRoom Q W₁.controls.ordinary) (pays e he).2 (fun x hx => hd (Finset.mem_union_right _ hx))
        (fun U hU => hreq U (List.mem_append_left _ hU)) (fun x hx => hs (hQs hx.1)) (fun x hx => hl (hQl hx.1))
  by_cases hfit : ∀ e ∈ S, OrdinaryRoomFits (passiveCore (P e) q r)
      (((workingList N W).member e).withRoom R.controls.ordinary) (R.member e)
  · have hreq : ∀ e ∈ S, ∀ U ∈ (R.member e).ordinaryDomainRequirements,
        U ∈ 𝓝 (Hilbert16.Blueprint.complexify (Fin.append b r)) → closure R.controls.ordinary.larger ⊆ U := by
      intro e he U hU near
      by_cases hmem : U ∈ ((workingList N W).member e).ordinaryDomainRequirements
      · obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, hl, -⟩, -⟩ := hext e he
        rcases List.mem_append.mp hmem with hmem | hmem
        · exact (closure_mono fun x hx => (hl hx).1).trans ((over e he).2.2 U hmem near)
        · obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hmem
          exact (closure_mono fun x hx => (hl hx).2).trans
            (((passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous.closure_preimage_subset _).trans
              (preimage_mono (rooms e he U₀ hU₀ (mem_nhds_of_preimage near))))
      · exact (hfit e he).2.1 U hU hmem
    obtain ⟨hover, hpays⟩ := step R.controls.ordinary subset_rfl subset_rfl hreq
    refine ⟨⟨R.controls.withRoom R.controls.ordinary, R.items⟩, hover, hpays, fun _ => ?_⟩
    obtain ⟨hlarger, hfits⟩ := fits fun e he =>
      fits_project (O := cutRoom N.controls.ordinary W.controls.ordinary) (over e he).2.1 (hfit e he)
    refine ⟨fun x hx => Set.mem_inter hx (hlarger (mem_image_of_mem _ hx)), fun e he => ?_⟩
    have hreqs : ∀ U ∈ ((workingList (⟨R.controls.withRoom R.controls.ordinary, R.items⟩ :
          ListRequest m (n + q) k v (Fin.append b r)) W₁).member e).ordinaryDomainRequirements,
        U ∉ (((workingList N W).member e).withRoom R.controls.ordinary).ordinaryDomainRequirements →
        closure R.controls.ordinary.larger ⊆ U := by
      intro U hU hnot
      rcases List.mem_append.mp hU with hU | hU
      · exact (hfit e he).2.1 U hU hnot
      · obtain ⟨U₀, hU₀, rfl⟩ := List.mem_map.mp hU
        have hnot₀ : U₀ ∉ ((W.member e).withRoom (projectList R).controls.ordinary).ordinaryDomainRequirements :=
          fun hmem => hnot (List.mem_append_right _ (List.mem_map.mpr ⟨U₀, hmem, rfl⟩))
        exact (closure_subset_projected R.controls.ordinary).trans
          (preimage_mono ((hfits e he).2.1 U₀ hU₀ hnot₀))
    exact ordinaryRoomFits_passive (P := P e) (S := (W.member e).withRoom (projectList R).controls.ordinary)
      (S' := W₁.member e) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      (closure_subset_projected R.controls.ordinary) hreqs (hfits e he)
  · obtain ⟨small, hs, hl, hsmall⟩ := exists_roomInRequirements (allRequirements R) R.controls.ordinary
    obtain ⟨hover, hpays⟩ := step small hs hl fun e _ U hU near => hsmall U (mem_allRequirements (R := R) (e := e) hU) near
    exact ⟨⟨R.controls.withRoom small, R.items⟩, hover, hpays, fun h => absurd h hfit⟩

/-! ### The answers -/

section Answers

variable {C : RealPacketField Tag F n b} {s : ℕ} {V : ServedChart C.core} {Y : Fin s → FrameAtom C.core}
  {P : Fin s → RealPacketField Tag F n b} {hP : ∀ e, (P e).core = (Y e).core}
  {G : Fin s → PacketRequest m n k b → ℝ}

theorem rooms_of_on (X : ListAnswers V (fun e => fieldAtom (Y e) (P e) (hP e)) G) {a : X.Answer}
    {S : Set (Fin s)} (on : X.On a S) : ∀ e ∈ S, RoomInRequirements ((X.working a).member e) :=
  fun e he => (X.fits a e (X.on_subset a S {e} (singleton_subset_iff.mpr he) on)).2.2

/-- The answers of the extended list of fields, over a served chart of the extended frame.
Source: `03-separation.tex:78–205`; `04-calculus.tex:34–77,95–134,223–241,1068–1105,1089–1144`. -/
def passiveAnswers (X : ListAnswers V (fun e => fieldAtom (Y e) (P e) (hP e)) G)
    (shape : ∀ e Q Q', Q.SameGrowthShape Q' → G e Q = G e Q') :
    ListAnswers (passiveServedChart (q := q) (r := r) V)
      (fun e => passiveFrameAtom (fieldAtom (Y e) (P e) (hP e)) (P e) rfl q r)
      (fun e Q => G e (passivePushRequest r Q)) where
  Answer := X.Answer × ListRequest m (n + q) k s (Fin.append b r)
  working a := workingList a.2 (X.working a.1)
  On a S := X.On a.1 S ∧ PassiveOver a.2 (X.working a.1) S
  on_subset a S S' hsub h := ⟨X.on_subset a.1 S S' hsub h.1, fun e he => h.2 e (hsub he)⟩
  cuts a e h := passiveCuts (P := P e) (R := a.2.member e)
    (O := cutRoom a.2.controls.ordinary (X.working a.1).controls.ordinary) (X.cuts a.1 e h.1)
  cuts_canonical a e h t ht := X.cuts_canonical a.1 e h.1 t ht
  ordinary a e h t ht := X.ordinary a.1 e h.1 (passiveOrdinaryProjection (𝕜 := ℝ) n q t) ht.2
  fits a e h := by
    obtain ⟨f₁, f₂, f₃⟩ := X.fits a.1 e h.1
    refine ⟨ordinaryRoomFits_passive (P := P e) (S := PacketRequest.empty (X.working a.1).controls.ordinary)
        (S' := { (X.working a.1).member e with ordinaryDomainRequirements := [] }) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (closure_cut_larger a.2.controls.ordinary (X.working a.1).controls.ordinary)
        (fun U hU _ => absurd hU List.not_mem_nil) f₁,
      backgroundRoomFits_passive (P := P e) (S := PacketRequest.empty (X.working a.1).controls.ordinary)
        (S' := (X.working a.1).member e) (by rfl) (by rfl) (by rfl) (by rfl)
        (closure_cut_larger a.2.controls.ordinary (X.working a.1).controls.ordinary) f₂, ?_⟩
    exact roomInRequirements_working (N := a.2.member e) (W := (X.working a.1).member e)
      (O := cutRoom a.2.controls.ordinary (X.working a.1).controls.ordinary) (fun x hx => hx.1)
      (closure_cut_larger a.2.controls.ordinary (X.working a.1).controls.ordinary)
      (h.2 e (mem_singleton e)).2.2 f₃
  initial R := by
    obtain ⟨ceiling, hpos, hR⟩ := X.initial (projectRequest r R)
    refine ⟨ceiling, hpos, fun Rw same => ?_⟩
    obtain ⟨small, hss, hsl, hsmall⟩ := exists_roomInRequirements Rw Rw.ordinary
    obtain ⟨room₀, hopen, hmem, bound, W₀, hW₀⟩ := hR (projectRequest r Rw) (sameItems_project same)
    refine ⟨passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' room₀ ∩ small.larger,
      (hopen.preimage (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous).inter small.larger_open,
      ⟨complexify_passive_mem hmem, small.closure_inside (subset_closure small.contains_germ)⟩, bound,
      roomRequest r (Rw.withRoom small) W₀ (cutRoom small W₀.ordinary), fun R' same' ceil => ?_⟩
    obtain ⟨a, W, hon, hmember, hlater, hjoins, hroom, hjet, htaylor, hsame⟩ :=
      hW₀ (projectRequest r R') (sameBeforeCeiling_project same') ceil
    refine ⟨(a, ⟨R'.withRoom small, fun _ => R'.withRoom small⟩),
      roomRequest r (R'.withRoom small) W (cutRoom small W.ordinary), ⟨hon, fun e _ => ?_⟩, fun e => ?_,
      later_working (room := small) hlater (fun x hx => ?_) (fun x hx => ?_), hjoins, fun x hx => ?_, hjet,
      htaylor, sameBeforeCeiling_working same' hsame small⟩
    · rw [hmember e]
      refine ⟨hlater.1.2.2.1, fun U hU => hlater.1.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (List.mem_map.mpr ⟨U, hU, rfl⟩), ?_⟩
      intro U hU near
      have hU' : U ∈ Rw.ordinaryDomainRequirements := by
        rw [← same'.ordinaryDomainRequirements]
        exact hU
      exact hsmall U hU' near
    · have ho : ((X.working a).member e).ordinary = W.ordinary := congrArg PacketRequest.ordinary (hmember e)
      exact congrArg₂ (fun A B => roomRequest r (R'.withRoom small) A (cutRoom small B)) (hmember e) ho
    · rw [same'.ordinary]
      exact hss hx.1
    · rw [same'.ordinary]
      exact hsl hx.1
    · exact Set.mem_inter hx.2 (hroom hx.1)
  later a S R hS on hext := by
    obtain ⟨a₁, on₁, pays₁, joins₁, fits₁⟩ := X.later a.1 S (projectList R) hS on.1 fun e he =>
      later_project (N := a.2.member e) (W := (X.working a.1).member e)
        (O := cutRoom a.2.controls.ordinary (X.working a.1).controls.ordinary) (fun x hx => hx.2)
        (fun x hx => hx.2) (hext e he)
    obtain ⟨N', over', pays', fits'⟩ := passiveLater (P := P) on.2 (rooms_of_on X on.1) hext pays₁ fits₁
    exact ⟨(a₁, N'), ⟨on₁, over'⟩, pays', joins₁, fits'⟩
  later_bounded a S hS on hjoins R₀ T := by
    obtain ⟨bound, hbound⟩ := X.later_bounded a.1 S hS on.1 hjoins (projectList R₀) T
    refine ⟨bound, fun R hj hitems hjet htaylor hext => ?_⟩
    obtain ⟨a₁, on₁, pays₁, joins₁, fits₁, hjet₁, htaylor₁⟩ := hbound (projectList R) hj
      (fun e he => congrArg (projectRequest r) (hitems e he)) hjet htaylor fun e he =>
        later_project (N := a.2.member e) (W := (X.working a.1).member e)
          (O := cutRoom a.2.controls.ordinary (X.working a.1).controls.ordinary) (fun x hx => hx.2)
          (fun x hx => hx.2) (hext e he)
    obtain ⟨N', over', pays', fits'⟩ := passiveLater (P := P) on.2 (rooms_of_on X on.1) hext pays₁ fits₁
    exact ⟨(a₁, N'), ⟨on₁, over'⟩, pays', joins₁, fits', hjet₁, htaylor₁⟩
  good a := passiveGoodSweeps (q := q) (r := r) (X.good a.1)
  reply a u index on ι A hA hC seed hseed δ hδ := by
    have hO : RoomOver (cutRoom a.2.controls.ordinary (X.working a.1).controls.ordinary) (X.working a.1).controls :=
      roomOver_cut _ _
    have h := X.reply a.1 index on.1 ι (cutPushFamily (R := a.2.controls) hO A) hA (carries_cutPush hO hC)
      (fun e i => cutPushFlagEvaluation (P := P (index e)) (T := (memberFamily (N := a.2) (W := X.working a.1)
          (O := cutRoom a.2.controls.ordinary (X.working a.1).controls.ordinary) A (index e)).test i)
        (hO.member (index e)) (seed e i))
      (fun e e' i => hseed e e' i) δ hδ
    have key := passiveListReply (Y := fun e => Y (index e)) (P := fun e => P (index e)) (hP := fun e => hP (index e))
      (N := a.2.select index) (W := (X.working a.1).select index)
      (O := cutRoom a.2.controls.ordinary (X.working a.1).controls.ordinary) (A := A) hO
      (fun e => (on.2 (index e) (mem_range_self e)).1)
      (fun e => X.cuts a.1 (index e) (X.on_subset a.1 _ _ (singleton_subset_iff.mpr (mem_range_self e)) on.1))
      seed (fun e => G (index e)) (fun e => shape (index e)) (fun _ => (X.good a.1).sets δ) h
    have same : (fun _ : Bool → Fin m → Tag => (passiveGoodSweeps (q := q) (r := r) (X.good a.1)).sets δ) =
        fun lift o => passiveInputProjection (𝕜 := ℝ) n q k ⁻¹'
          (fun _ : Bool → Fin m → Tag => (X.good a.1).sets δ) lift o := by
      funext lift o
      exact passiveGoodSweeps_sets (X.good a.1) δ o
    first
      | (rw [same]; exact key)
      | exact same ▸ key
      | exact same.symm ▸ key

open Hilbert16.CleanRoom.JointGrowth.ReserveDraft in
/-- Project the admitted tests of the passive family before reading their literal answer. -/
def passivePreparedAnswers (X : PreparedListAnswers V (fun e => fieldAtom (Y e) (P e) (hP e)) G)
    (shape : ∀ e Q Q', Q.SameGrowthShape Q' → G e Q = G e Q') :
    PreparedListAnswers (passiveServedChart (q := q) (r := r) V)
      (fun e => passiveFrameAtom (fieldAtom (Y e) (P e) (hP e)) (P e) rfl q r)
      (fun e Q => G e (passivePushRequest r Q)) where
  Answer := X.Answer × ListRequest m (n + q) k s (Fin.append b r)
  working a := workingList a.2 (X.working a.1)
  On a S := X.On a.1 S ∧ PassiveOver a.2 (X.working a.1) S
  on_subset a S S' hsub h := ⟨X.on_subset a.1 S S' hsub h.1, fun e he => h.2 e (hsub he)⟩
  cuts a e h := passiveCuts (P := P e) (R := a.2.member e)
    (O := cutRoom a.2.controls.ordinary (X.working a.1).controls.ordinary) (X.cuts a.1 e h.1)
  cuts_canonical a e h t ht := X.cuts_canonical a.1 e h.1 t ht
  ordinary a e h t ht := X.ordinary a.1 e h.1 (passiveOrdinaryProjection (𝕜 := ℝ) n q t) ht.2
  fits a e h := by
    obtain ⟨f₁, f₂, f₃⟩ := X.fits a.1 e h.1
    refine ⟨ordinaryRoomFits_passive (P := P e) (S := PacketRequest.empty (X.working a.1).controls.ordinary)
        (S' := { (X.working a.1).member e with ordinaryDomainRequirements := [] }) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (closure_cut_larger a.2.controls.ordinary (X.working a.1).controls.ordinary)
        (fun U hU _ => absurd hU List.not_mem_nil) f₁,
      backgroundRoomFits_passive (P := P e) (S := PacketRequest.empty (X.working a.1).controls.ordinary)
        (S' := (X.working a.1).member e) (by rfl) (by rfl) (by rfl) (by rfl)
        (closure_cut_larger a.2.controls.ordinary (X.working a.1).controls.ordinary) f₂, ?_⟩
    exact roomInRequirements_working (N := a.2.member e) (W := (X.working a.1).member e)
      (O := cutRoom a.2.controls.ordinary (X.working a.1).controls.ordinary) (fun x hx => hx.1)
      (closure_cut_larger a.2.controls.ordinary (X.working a.1).controls.ordinary)
      (h.2 e (mem_singleton e)).2.2 f₃
  initial R := by
    obtain ⟨ceiling, hpos, hR⟩ := X.initial (projectRequest r R)
    refine ⟨ceiling, hpos, fun Rw same => ?_⟩
    obtain ⟨small, hss, hsl, hsmall⟩ := exists_roomInRequirements Rw Rw.ordinary
    obtain ⟨room₀, hopen, hmem, bound, W₀, hW₀⟩ := hR (projectRequest r Rw) (sameItems_project same)
    refine ⟨passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' room₀ ∩ small.larger,
      (hopen.preimage (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous).inter small.larger_open,
      ⟨complexify_passive_mem hmem, small.closure_inside (subset_closure small.contains_germ)⟩, bound,
      roomRequest r (Rw.withRoom small) W₀ (cutRoom small W₀.ordinary), fun R' same' ceil => ?_⟩
    obtain ⟨a, W, hon, hmember, hlater, hjoins, hroom, hjet, htaylor, hsame⟩ :=
      hW₀ (projectRequest r R') (sameBeforeCeiling_project same') ceil
    refine ⟨(a, ⟨R'.withRoom small, fun _ => R'.withRoom small⟩),
      roomRequest r (R'.withRoom small) W (cutRoom small W.ordinary), ⟨hon, fun e _ => ?_⟩, fun e => ?_,
      later_working (room := small) hlater (fun x hx => ?_) (fun x hx => ?_), hjoins, fun x hx => ?_, hjet,
      htaylor, sameBeforeCeiling_working same' hsame small⟩
    · rw [hmember e]
      refine ⟨hlater.1.2.2.1, fun U hU => hlater.1.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (List.mem_map.mpr ⟨U, hU, rfl⟩), ?_⟩
      intro U hU near
      have hU' : U ∈ Rw.ordinaryDomainRequirements := by
        rw [← same'.ordinaryDomainRequirements]
        exact hU
      exact hsmall U hU' near
    · have ho : ((X.working a).member e).ordinary = W.ordinary := congrArg PacketRequest.ordinary (hmember e)
      exact congrArg₂ (fun A B => roomRequest r (R'.withRoom small) A (cutRoom small B)) (hmember e) ho
    · rw [same'.ordinary]
      exact hss hx.1
    · rw [same'.ordinary]
      exact hsl hx.1
    · exact Set.mem_inter hx.2 (hroom hx.1)
  later a S R hS on hext := by
    obtain ⟨a₁, on₁, pays₁, joins₁, fits₁⟩ := X.later a.1 S (projectList R) hS on.1 fun e he =>
      later_project (N := a.2.member e) (W := (X.working a.1).member e)
        (O := cutRoom a.2.controls.ordinary (X.working a.1).controls.ordinary) (fun x hx => hx.2)
        (fun x hx => hx.2) (hext e he)
    obtain ⟨N', over', pays', fits'⟩ := passiveLater (P := P) on.2 (fun e he =>
      (X.fits _ e (X.on_subset _ _ _ (singleton_subset_iff.mpr he) on.1)).2.2) hext pays₁ fits₁
    exact ⟨(a₁, N'), ⟨on₁, over'⟩, pays', joins₁, fits'⟩
  later_bounded a S hS on hjoins R₀ T := by
    obtain ⟨bound, hbound⟩ := X.later_bounded a.1 S hS on.1 hjoins (projectList R₀) T
    refine ⟨bound, fun R hj hitems hjet htaylor hext => ?_⟩
    obtain ⟨a₁, on₁, pays₁, joins₁, fits₁, hjet₁, htaylor₁⟩ := hbound (projectList R) hj
      (fun e he => congrArg (projectRequest r) (hitems e he)) hjet htaylor fun e he =>
        later_project (N := a.2.member e) (W := (X.working a.1).member e)
          (O := cutRoom a.2.controls.ordinary (X.working a.1).controls.ordinary) (fun x hx => hx.2)
          (fun x hx => hx.2) (hext e he)
    obtain ⟨N', over', pays', fits'⟩ := passiveLater (P := P) on.2 (fun e he =>
      (X.fits _ e (X.on_subset _ _ _ (singleton_subset_iff.mpr he) on.1)).2.2) hext pays₁ fits₁
    exact ⟨(a₁, N'), ⟨on₁, over'⟩, pays', joins₁, fits', hjet₁, htaylor₁⟩
  good a := passiveGoodSweeps (q := q) (r := r) (X.good a.1)
  reserve a := X.reserve a.1
  reserve_nonnegative a := X.reserve_nonnegative a.1
  reply a u index on ι B hB hC seed hseed δ hδ := by
    let A := B.weaken (refines_replyReference (workingList a.2 (X.working a.1)).controls (X.reserve_nonnegative a.1)) rfl
    let Wₑ := replyReferenceRequest (X.working a.1).controls (X.reserve a.1) (X.reserve_nonnegative a.1)
    have hO : RoomOver (cutRoom a.2.controls.ordinary (X.working a.1).controls.ordinary) (X.working a.1).controls :=
      roomOver_cut _ _
    have hEarlier : RoomOver (cutRoom a.2.controls.ordinary (X.working a.1).controls.ordinary) Wₑ := hO
    have h := X.reply a.1 index on.1 ι (cutPushFamily (R := a.2.controls) hEarlier B) hB (carries_cutPush hEarlier hC)
      (fun e i => cutPushFlagEvaluation (P := P (index e)) (T := (memberFamily (N := a.2) (W := X.working a.1)
          (O := cutRoom a.2.controls.ordinary (X.working a.1).controls.ordinary) A (index e)).test i)
        (hO.member (index e)) (seed e i))
      (fun e e' i => hseed e e' i) δ hδ
    have key := passiveListReply (Y := fun e => Y (index e)) (P := fun e => P (index e)) (hP := fun e => hP (index e))
      (N := a.2.select index) (W := (X.working a.1).select index)
      (O := cutRoom a.2.controls.ordinary (X.working a.1).controls.ordinary) (A := A) hO
      (fun e => (on.2 (index e) (mem_range_self e)).1)
      (fun e => X.cuts a.1 (index e) (X.on_subset a.1 _ _ (singleton_subset_iff.mpr (mem_range_self e)) on.1))
      seed (fun e => G (index e)) (fun e => shape (index e)) (fun _ => (X.good a.1).sets δ) h
    have same : (fun _ : Bool → Fin m → Tag => (passiveGoodSweeps (q := q) (r := r) (X.good a.1)).sets δ) =
        fun lift o => passiveInputProjection (𝕜 := ℝ) n q k ⁻¹'
          (fun _ : Bool → Fin m → Tag => (X.good a.1).sets δ) lift o := by
      funext lift o
      exact passiveGoodSweeps_sets (X.good a.1) δ o
    first
      | (rw [same]; exact key)
      | exact same ▸ key
      | exact same.symm ▸ key

#print axioms passivePreparedAnswers

end Answers

/-- A list of fields answered over a served chart has, after a passive extension, answers over the passive served
chart, with the growth constants of the pushed requests.
Source: `03-separation.tex:78–205`; `04-calculus.tex:34–77,95–134,223–241,1068–1105,1089–1144`. -/
theorem passiveServedAnswers : PassiveServedAnswers := by
  intro Tag m n k s F b C V Y P hP G shape X q r
  have hY : (fun e => fieldAtom (Y e) (P e) (hP e)) = Y := funext fun e => fieldAtom_eq (Y e) (P e) (hP e)
  have X' : ListAnswers V (fun e => fieldAtom (Y e) (P e) (hP e)) G := by
    rw [hY]
    exact X
  exact ⟨passiveServedChart (q := q) (r := r) V, fun e Q => G e (passivePushRequest r Q),
    fun e Q Q' h => shape e _ _ (sameGrowthShape_push h), ⟨passiveAnswers (q := q) (r := r) X' shape⟩⟩

#print axioms passiveLater
#print axioms passiveAnswers
#print axioms passiveServedAnswers

end Hilbert16.CleanRoom.PassiveLaw
