import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.FrameMembers
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PassiveAnswers
import Hilbert16.CleanRoom.PassiveChart
import Hilbert16.CleanRoom.PassiveCoherence
import Hilbert16.CleanRoom.PassiveEstimates
import Hilbert16.CleanRoom.PassiveJoint
import Hilbert16.CleanRoom.PassiveListCore
import Hilbert16.CleanRoom.PassiveReply
import Hilbert16.CleanRoom.PassiveServed
import Hilbert16.CleanRoom.SectionCoherence
import Hilbert16.CleanRoom.SectionJoint
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Push
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.RequestRooms.AngularRooms
/-! # The law of a list under a passive extension

The law of a list over a served chart passes to the law of the extended list over the passive served chart, in the
cylinder over the neighbourhood and at the same order. The service of the rooms passes as the service of the frame
does, with the depth of the old chart read through the projection. The slow backgrounds pass through the projection,
the raw functions keep their terminal marks and their germs at the marks, the trees keep their children, so the
members stay pruned at their zero prefixes, the coherence holds at the same order and the answers pass. With the
joint law of the extended list (from the answers, over the passive served chart), the record of a list passes to the
record of the extended list: the hidden list is cut to the frame and the members which the list names, each a field.
Source: `02-flags.tex:305–336,581–697`; `03-separation.tex:91–147,276–277`;
`04-calculus.tex:34–77,90–158,223–241,407–429,494–537,663–713,1068–1105,1089–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PassiveLaw

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n} {r : Space q}

/-! ### Projected families and their seeds -/

section Project

variable {Q : PacketRequest m (n + q) k (Fin.append b r)} {ι : Type}

theorem source_project (T : PacketTest F (n + q) (Fin.append b r) Q) (u : ℝ) :
    passiveInputProjection (𝕜 := ℝ) n q k (packetRealSourcePath T u) = packetRealSourcePath (projectTest T) u := by
  change passiveInputProjection (𝕜 := ℝ) n q k
      (Fin.append (T.ordinary.real_reference u) fun j => (Complex.exp (T.path.freeLog u j)).re) =
    Fin.append (passiveOrdinaryProjection (𝕜 := ℝ) n q (T.ordinary.real_reference u))
      fun j => (Complex.exp (T.path.freeLog u j)).re
  exact passiveInputProjection_append _ _

/-- Taylor controls of a family give those of its projection, coordinate by coordinate. -/
def taylorControl_project {A : ControlledPacketTests F (Fin.append b r) Q ι} {M : ℕ} (T : OrdinaryTaylorControl A M) :
    OrdinaryTaylorControl (projectFamily A) M where
  constant := T.constant
  constant_positive := T.constant_positive
  smallJets := T.smallJets
  real_jet_bound i j a ha u hu hf := T.real_jet_bound i (Fin.castAdd q j) a ha u hu hf
  positive_jet_small L i j a ha hM u hu hf hL := T.positive_jet_small L i (Fin.castAdd q j) a ha hM u hu hf hL
  comparison i sign band j u v huv hf := T.comparison i sign band (Fin.castAdd q j) u v huv hf

/-- A family which the passive served chart carries projects to a family which the old chart carries. -/
theorem carries_project {K : PacketCore Tag F n b} {V : ServedChart K} {A : ControlledPacketTests F (Fin.append b r) Q ι}
    (h : (passiveServedChart (q := q) (r := r) V).carrier.Carries A) : V.carrier.Carries (projectFamily A) := by
  have h' := (passiveServedChart (q := q) (r := r) V).carrier_carries.mp h
  refine V.carrier_carries.mpr ⟨fun i => h'.tuned i, fun i => h'.side_power i, fun i t ht => ?_,
    h'.taylor.map fun T => taylorControl_project T⟩
  obtain ⟨h1, h2⟩ := h'.references i t ht
  have hs := source_project (A.test i) t
  refine ⟨?_, ?_⟩
  · change packetRealSourcePath (projectTest (A.test i)) t ∈ V.chart.realDomain
    rw [← hs]
    exact h1
  · change (A.test i).path.referenceBackground t =
      V.chart.realBackgroundFunction (packetRealSourcePath (projectTest (A.test i)) t)
    rw [← hs]
    exact h2

/-- The retained determinations of a seed of the passive chart, carried to the old chart along the projected test. -/
def projectFlagEvaluation {K : PacketCore Tag F n b} {T : PacketTest F (n + q) (Fin.append b r) Q}
    (E : PacketFlagEvaluation (passiveChart K q r) T) : PacketFlagEvaluation K (projectTest T) where
  lift := E.lift
  root_lifts := E.root_lifts
  background sign j l := passivePushLifted (projectTest_input T) (E.background sign j l)
  logarithm sign j l := passivePushLifted (projectTest_input T) (E.logarithm sign j l)
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  cutoffDomain := E.cutoffDomain
  cutoff c := passivePushLifted (projectTest_input T) (E.cutoff c)

end Project

/-! ### Marks, germs and trees -/

theorem terminalMarksFree_passive {K : PacketAtlas Tag F n b} (h : TerminalMarksFree K) :
    TerminalMarksFree (passiveAtlas (k := k) r K) := by
  intro sign ν ρ t
  obtain ⟨ρ', ht, hd, hv⟩ := h sign ν ρ t
  exact ⟨ρ', ht, congrArg (fun D => passiveInputProjection (𝕜 := ℂ) n q k ⁻¹' D) hd,
    congrArg (fun f => fun x => f (passiveInputProjection (𝕜 := ℂ) n q k x)) hv⟩

theorem zeroPrefixPruned_passive {P : RealPacketField Tag F n b} (h : ZeroPrefixPruned P.core) :
    ZeroPrefixPruned (passiveCore P q r) := h

theorem sameGermAt_passive {g : LiftedFunction Tag (n + k)} {t t' : Tag} {y : ComplexSpace ((n + q) + k)}
    (h : SameGermAt g t t' (passiveInputProjection (𝕜 := ℂ) n q k y)) : SameGermAt (passivePull n q k g) t t' y := by
  intro ρ
  obtain ⟨ρ', hρ'⟩ := h ⟨ρ.representative, ρ.contains, ρ.same_lift⟩
  exact ⟨⟨ρ'.representative, ρ'.contains, ρ'.same_lift⟩, germ_passive g rfl hρ'⟩

theorem sameGerms_passive {K : PacketCore Tag F n b} {sign : Bool} {j : Fin m} {t t' : Tag}
    {y : ComplexSpace ((n + q) + k)} (h : SameGerms K sign j t t' (passiveInputProjection (𝕜 := ℂ) n q k y)) :
    SameGerms (passiveChart K q r) sign j t t' y where
  raw α hα := sameGermAt_passive (h.raw α hα)
  backgroundRaw l α hα := sameGermAt_passive (h.backgroundRaw l α hα)
  background l := sameGermAt_passive (h.background l)
  logarithm l := sameGermAt_passive (h.logarithm l)

/-- A scalar read at the marks of a served chart is read at the marks of the passive served chart.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:95–109,141–158,223–241,663–694,927–939`. -/
theorem readsAtMarks_passive {C : PacketCore Tag F n b} (V : ServedChart C) {K : PacketCore Tag F n b}
    (h : ReadsAtMarks V.carrier V.mark K) :
    ReadsAtMarks (passiveServedChart (q := q) (r := r) V).carrier V.mark (passiveChart K q r) := by
  intro W ι A hrooms hcarry seed
  obtain ⟨far, hfar, hsame⟩ := h (projectFamily A) hrooms (carries_project hcarry)
    fun i => projectFlagEvaluation (seed i)
  refine ⟨far, hfar, fun i sign j z hz hready => ?_⟩
  have g := hsame i sign j z hz hready
  have e : ((projectFamily A).test i).input z = passiveInputProjection (𝕜 := ℂ) n q k ((A.test i).input z) :=
    (projectTest_input (A.test i) z).symm
  rw [e] at g
  exact sameGerms_passive g

/-! ### Coherence at one order -/

/-- The coherence of a field at one order passes to its passive extension at the same order. -/
theorem coherence_passive {P : RealPacketField Tag F n b} {order : ℕ}
    (hK : ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest P.core R, PacketCoherence P.core order plan) :
    ∀ plan : ∀ R : PacketRequest m (n + q) k (Fin.append b r), PlannedPacketRequest (passiveCore P q r) R,
      PacketCoherence (passiveCore P q r) order plan := by
  classical
  intro plan
  have pair : ∀ R R' : PacketRequest m (n + q) k (Fin.append b r),
      SectionLaw.PairCoherent (passiveCore P q r) order (plan R) (plan R') ∧
        SectionLaw.PairFlagCoherent (passiveCore P q r) order (plan R) (plan R') := by
    intro R R'
    let X := projectRequest r (plan R).working
    let X' := projectRequest r (plan R').working
    let base : ∀ Y : PacketRequest m n k b, PlannedPacketRequest P.core Y := fun Y => (initialSourcePlan P.core Y).choose
    let old : ∀ Y : PacketRequest m n k b, PlannedPacketRequest P.core Y := fun Y =>
      if h1 : Y = X then h1 ▸ oldPlan (plan R) else if h2 : Y = X' then h2 ▸ oldPlan (plan R') else base Y
    have e1 : old X = oldPlan (plan R) := by
      simp only [old, dif_pos]
    have hold : SectionLaw.PairCoherent P.core order (oldPlan (plan R)) (oldPlan (plan R')) ∧
        SectionLaw.PairFlagCoherent P.core order (oldPlan (plan R)) (oldPlan (plan R')) := by
      by_cases hXX : X' = X
      · exact pairCoherent_congr (P₁ := oldPlan (plan R)) (P₂ := oldPlan (plan R')) hXX.symm rfl
          (SectionLaw.pairCoherent_of_eq (hK old) e1 e1)
      · have e2 : old X' = oldPlan (plan R') := by
          simp only [old, dif_neg hXX, dif_pos]
        exact SectionLaw.pairCoherent_of_eq (hK old) e1 e2
    exact ⟨pairCoherent_passive hold.1, pairFlagCoherent_passive hold.2⟩
  exact ⟨fun R R' => (pair R R').1, fun R R' => (pair R R').2⟩

/-! ### The service of the rooms -/

/-- The depth of the old chart below the real ray, read through the projection. -/
def passiveDepth {K : PacketCore Tag F n b} (d : RayDepth K) : RayDepth (passiveChart K q r) where
  value P t x := d.value P t (passiveInputProjection (𝕜 := ℝ) n q k x)
  continuous P tuned := by
    have hmap : Continuous fun x : ℝ × Space ((n + q) + k) => (x.1, passiveInputProjection (𝕜 := ℝ) n q k x.2) :=
      continuous_fst.prodMk ((passiveInputProjection (𝕜 := ℝ) n q k).continuous.comp continuous_snd)
    refine (d.continuous P tuned).comp hmap.continuousOn fun x hx l => ?_
    change 0 < passiveInputProjection (𝕜 := ℝ) n q k x.2 (Fin.natAdd n l)
    rw [passiveInputProjection_free]
    exact hx l

section Rooms

variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}

theorem servesRoomsAt_passive {K : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {depth : RayDepth K}
    {jets : ℕ} {W : PacketRequest m (n + q) k (Fin.append b r)} {side lead : ℝ}
    (h : ServesRoomsAt K mark order power near depth jets (projectRequest r W) side lead) :
    ServesRoomsAt (passiveChart K q r) mark order power (passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' near)
      (passiveDepth depth) jets W side lead := by
  intro n₁ b₁ R₁ ι A hside hjoin hjet htaylor hrooms hexplicit inner hinner hpower near' X hnear hlarger hanchor
  obtain ⟨far, hfar, D, hD, hserve⟩ := h A hside hjoin hjet htaylor hrooms hexplicit inner hinner hpower X.passiveHalf
    (by rintro _ ⟨y, hy, rfl⟩; exact hnear hy) (by rintro _ ⟨y, hy, rfl⟩; exact mem_image_of_mem _ (hlarger hy))
    hanchor
  refine ⟨⟨far.comparisons ++ (rateGapThreshold A).comparisons⟩, fun e he => ?_, D, hD, fun κ index hserved => ?_⟩
  · rcases List.mem_append.mp he with he | he
    · exact hfar e he
    · exact (rateGapThreshold_shape A he).1
  obtain ⟨S, hbounds, hstart, hlead⟩ := hserve κ index (fun a => servedWith_passiveHalf (far := far) (hserved a))
  obtain ⟨p, hside', hp⟩ := S.angular
  obtain ⟨Sv, hSv⟩ := FrameServing.exists_ofMembers X index hside' S.actual.commonBound_positive
    (passiveMember S hlarger hp) (fun a => ready_append_right (hserved a).1) S.growth S.growth_pos
    (fun a ρ => passive_grows S a ρ)
  have hsource (a : κ) (u : ℝ) : passiveInputProjection (𝕜 := ℝ) n q k
      (packetRealSourcePath (passiveMember S hlarger hp a).test u) = packetRealSourcePath (S.actual.test a) u :=
    passiveMemberTest_source (range := passive_room_range S hlarger a) (start := passive_room_start S a)
      (passive_room_reference S a) u
  refine ⟨Sv, ⟨fun a => ?_, fun a => ?_, fun a u hu => ?_, fun a sign j hj u hu => ?_⟩, fun a => ?_,
    fun step hs a hl => ?_⟩
  · rw [hSv a]
    exact hbounds.weight a
  · rw [hSv a]
    exact hbounds.buffer a
  · rw [hSv a] at hu ⊢
    show 0 < depth.value (S.actual.test a).path.freeLog u
      (passiveInputProjection (𝕜 := ℝ) n q k (packetRealSourcePath (passiveMember S hlarger hp a).test u))
    rw [hsource a u]
    exact hbounds.positive a u hu
  · rw [hSv a] at hu ⊢
    show ((S.actual.test a).geometry.room sign j).lower u ≤ -(min (1 / (S.actual.test a).path.rate j u)
      (depth.value (S.actual.test a).path.freeLog u
        (passiveInputProjection (𝕜 := ℝ) n q k (packetRealSourcePath (passiveMember S hlarger hp a).test u))) / D)
    rw [hsource a u]
    exact hbounds.first a sign j hj u hu
  · rw [hSv a]
    exact hstart a
  · rw [hSv a]
    exact hlead step hs a (leadsBy_passiveHalf (far := far) hl)

theorem servesRoomsWith_passive {K : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {depth : RayDepth K}
    {jets : ℕ} {W : PacketRequest m (n + q) k (Fin.append b r)}
    (h : ServesRoomsWith K mark order power near depth jets (projectRequest r W)) :
    ServesRoomsWith (passiveChart K q r) mark order power (passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' near)
      (passiveDepth depth) jets W := by
  obtain ⟨lead, hlead, hall⟩ := h
  refine ⟨lead, hlead, fun W' same below => ?_⟩
  obtain ⟨side, hs⟩ := hall (projectRequest r W') (sameBeforeCeiling_project same) below
  exact ⟨side, servesRoomsAt_passive (W := W') hs⟩

end Rooms

theorem serviceRooms_passive {K : PacketCore Tag F n b} (V : ServedChart K) {near : Set (ComplexSpace n)}
    (h : ServiceRooms V near) :
    ServiceRooms (passiveServedChart (q := q) (r := r) V) (passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' near) := by
  obtain ⟨depth, ceiling, positive, all⟩ := h
  refine ⟨passiveDepth depth, ceiling, positive, fun T => ?_⟩
  obtain ⟨jets, hT⟩ := all T
  exact ⟨jets, fun p low high W jet taylor below => servesRoomsWith_passive (hT p low high (projectRequest r W) jet taylor below)⟩

theorem slowBackgroundsIn_passive {K : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {J : ℕ}
    (h : SlowBackgroundsIn K near J) :
    SlowBackgroundsIn (passiveChart K q r) (passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' near) J := by
  obtain ⟨jets, hall⟩ := h
  refine ⟨jets, ?_⟩
  intro n₁ b₁ R₁ ι A hj ht htuned O box hbox hsub hrange hslow
  obtain ⟨M, H, hM, hfar, hbound⟩ := hall A hj ht htuned O.passiveHalf (passiveOrdinaryProjection (𝕜 := ℂ) n q '' box)
    (hbox.image (passiveOrdinaryProjection (𝕜 := ℂ) n q).continuous) (by rintro _ ⟨y, hy, rfl⟩; exact hsub hy)
    (fun i z hz => mem_image_of_mem _ (hrange i (interpolationStrip_half O.width_positive hz))) hslow.passiveHalf
  refine ⟨M, H, hM, hfar, fun i lower t hlt hcut hstart hray hready l a ha => ?_⟩
  have hb := hbound i lower t hlt hcut hstart hray hready l a ha
  have e : (fun s : ℝ => K.realBackgroundFunction (freePathInput (A.test i).path (O.passiveHalf.reference i) s) l) =
      fun s => (passiveChart K q r).realBackgroundFunction (freePathInput (A.test i).path (O.reference i) s) l := by
    funext s
    exact congrArg (fun x => K.realBackgroundFunction x l) (freePathInput_passive _ _ s).symm
  rw [e] at hb
  exact hb

theorem roomService_passive {K : PacketCore Tag F n b} (V : ServedChart K) {near : Set (ComplexSpace n)}
    (h : RoomService V near) :
    RoomService (passiveServedChart (q := q) (r := r) V) (passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' near) where
  neighbourhood := realNeighbourhood_passive h.neighbourhood
  slow J := slowBackgroundsIn_passive (h.slow J)
  rooms := serviceRooms_passive V h.rooms

/-! ### The law of a list and the record -/

section Law

variable {C : RealPacketField Tag F n b} {v : ℕ}

/-- The answers of a list of fields, over the passive served chart. -/
def passiveAnswersOf {V : ServedChart C.core} {Y : Fin v → FrameAtom C.core} {P : Fin v → RealPacketField Tag F n b}
    (hP : ∀ e, (P e).core = (Y e).core) {G : Fin v → PacketRequest m n k b → ℝ} (X : ListAnswers V Y G)
    (shape : ∀ e Q Q', Q.SameGrowthShape Q' → G e Q = G e Q') :
    ListAnswers (passiveServedChart (q := q) (r := r) V) (fun e => passiveFrameAtom (Y e) (P e) (hP e) q r)
      (fun e Q => G e (passivePushRequest r Q)) :=
  passiveAnswers (hP := hP)
    (cast (congrArg (fun L => ListAnswers V L G) (funext fun e => fieldAtom_eq (Y e) (P e) (hP e)).symm) X) shape

/-- The law of a finite list of fields passes to the passive extension.
Source: `04-calculus.tex:34–77,90–158,223–241,407–429,494–537,663–713,1068–1105,1089–1144`. -/
theorem finiteListLaw_passive {V : ServedChart C.core} {near : Set (ComplexSpace n)} {order : ℕ}
    {Y : Fin v → FrameAtom C.core} {P : Fin v → RealPacketField Tag F n b} (hP : ∀ e, (P e).core = (Y e).core)
    (h : FiniteListLaw V near order Y) :
    FiniteListLaw (passiveServedChart (q := q) (r := r) V) (passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' near) order
      (fun e => passiveFrameAtom (Y e) (P e) (hP e) q r) where
  service := roomService_passive V h.service
  background_marks l := terminalMarksFree_passive (h.background_marks l)
  marks e := terminalMarksFree_passive (by rw [hP e]; exact h.marks e)
  reads := ⟨readsAtMarks_passive V h.reads.1, fun e => readsAtMarks_passive V (K := (P e).core) (by rw [hP e]; exact h.reads.2 e)⟩
  coherent e := coherence_passive (by rw [hP e]; exact h.coherent e)
  answered := by
    obtain ⟨G, shape, ⟨X⟩⟩ := h.answered
    exact ⟨fun e Q => G e (passivePushRequest r Q), fun e Q Q' hs => shape e _ _ (sameGrowthShape_push hs),
      ⟨passiveAnswersOf hP X shape⟩⟩
  inside e := preimage_mono (by rw [hP e]; exact h.inside e)
  zero_pruned e := zeroPrefixPruned_passive (by rw [hP e]; exact h.zero_pruned e)

/-- The law of a list of fields passes to the law of the extended list over the passive extension of the frame.
Source: `04-calculus.tex:34–77,95–134,223–241,1068–1105,1089–1144`. -/
theorem listedLaw_passive {Y : Fin v → FrameAtom C.core} {P : Fin v → RealPacketField Tag F n b}
    (hP : ∀ e, (P e).core = (Y e).core) (h : ListedLaw C.core Y) (q : ℕ) (r : Space q) :
    ListedLaw (passiveCore C q r) (fun e => passiveFrameAtom (Y e) (P e) (hP e) q r) := by
  obtain ⟨V, near, order, law, rooms, regime, c₀, hc₀⟩ := h
  obtain ⟨A⟩ := regime
  exact ⟨passiveServedChart (q := q) (r := r) V, _, order, finiteListLaw_passive hP law, serviceRooms_passive V rooms,
    ⟨(passiveRegime_of C A q r).choose⟩, c₀, passiveCore_congr ((hP c₀).trans hc₀) q r⟩

/-- The joint law of the extended list, from the law of the list and the joint law of a list with answers.
Source: `04-calculus.tex:34–77,95–134,223–241,1068–1105,1089–1144`. -/
theorem jointLaw_passive (joint : SectionLaw.AnsweredJointLaw) {Y : Fin v → FrameAtom C.core}
    {P : Fin v → RealPacketField Tag F n b} (hP : ∀ e, (P e).core = (Y e).core) (h : ListedLaw C.core Y)
    (room : ∀ e, C.core.realDomain ⊆ (Y e).core.realDomain) (q : ℕ) (r : Space q) :
    JointLaw (passiveCore C q r) (fun e => passiveFrameAtom (Y e) (P e) (hP e) q r) := by
  obtain ⟨V, near, order, law, -, regime, -⟩ := h
  exact passiveJointLaw_of_answers joint passiveCoherenceLaw passiveServedAnswers V Y P hP regime room
    (fun e => ⟨order, law.coherent e⟩) law.answered q r

end Law

/-- The law of a list passes to every part of the list which keeps the frame. -/
theorem listedLaw_select {K : PacketCore Tag F n b} {v : ℕ} {Y : Fin v → FrameAtom K} (h : ListedLaw K Y) {u : ℕ}
    (index : Fin u ↪ Fin v) (frame : ∃ c, (Y (index c)).core = K) : ListedLaw K fun e => Y (index e) := by
  obtain ⟨V, near, order, law, one, regime, -, -⟩ := h
  exact ⟨V, near, order, law.select index, one, regime, frame⟩

/-- The hidden list of a record of fields cut to the frame and the named members, each with the field it names (the
frame for the frame): the cut list keeps the law of a list, and every named member is the field at its index. -/
theorem passive_selection {s : ℕ} {C : RealPacketField Tag F n b} {X : Fin s → RealPacketField Tag F n b}
    (h : ∃ (t : ℕ) (Y : Fin t → FrameAtom C.core) (index : Fin s → Fin t), (∀ e, (Y (index e)).core = (X e).core) ∧
      (∀ e, C.core.realDomain ⊆ (Y e).core.realDomain) ∧ ListedLaw C.core Y) :
    ∃ (t : ℕ) (Y : Fin t → FrameAtom C.core) (P : Fin t → RealPacketField Tag F n b)
      (hP : ∀ j, (P j).core = (Y j).core) (index : Fin s → Fin t),
      (∀ e, (P (index e)).core = (X e).core) ∧ (∀ j, C.core.realDomain ⊆ (Y j).core.realDomain) ∧
        ListedLaw C.core Y := by
  classical
  obtain ⟨t, Y, index, same, room, law⟩ := h
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, (Y c₀).core = C.core := by
    obtain ⟨-, -, -, -, -, -, c₀, hc₀⟩ := law
    exact ⟨c₀, hc₀⟩
  let S : Finset (Fin t) := insert c₀ (Finset.univ.image index)
  let emb : Fin S.card ↪ Fin t := (S.orderEmbOfFin rfl).toEmbedding
  have mem (j : Fin S.card) : emb j ∈ S := S.orderEmbOfFin_mem rfl j
  have pos (e : Fin s) : ∃ j, emb j = index e := by
    have h : index e ∈ (S : Set (Fin t)) :=
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
    rw [← Finset.range_orderEmbOfFin S rfl] at h
    exact h
  have pos₀ : ∃ j, emb j = c₀ := by
    have h : c₀ ∈ (S : Set (Fin t)) := Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    rw [← Finset.range_orderEmbOfFin S rfl] at h
    exact h
  let field : Fin S.card → RealPacketField Tag F n b := fun j =>
    if hj : ∃ e, index e = emb j then X hj.choose else C
  have hfield (j : Fin S.card) : (field j).core = (Y (emb j)).core := by
    by_cases hj : ∃ e, index e = emb j
    · simp only [field, dif_pos hj]
      rw [← same hj.choose, hj.choose_spec]
    · simp only [field, dif_neg hj]
      have h0 : emb j = c₀ := by
        rcases Finset.mem_insert.mp (mem j) with h0 | h0
        · exact h0
        · obtain ⟨e, -, he⟩ := Finset.mem_image.mp h0
          exact absurd ⟨e, he⟩ hj
      rw [h0, hc₀]
  let index' : Fin s → Fin S.card := fun e => (pos e).choose
  have sel : ListedLaw C.core fun j => Y (emb j) :=
    listedLaw_select law emb ⟨pos₀.choose, by rw [pos₀.choose_spec]; exact hc₀⟩
  refine ⟨S.card, fun j => Y (emb j), field, hfield, index', fun e => ?_, fun j => room (emb j), sel⟩
  have hj : emb (index' e) = index e := (pos e).choose_spec
  rw [hfield (index' e), hj]
  exact same e

/-- The members of a list of fields selected from a list with the law of a list pass to members of the extended list
selected from a list with the law of a list: the hidden list is cut to the frame and the named members.
Source: `04-calculus.tex:95–109,185–241,1068–1105,1121–1133`. -/
theorem listed_passive {s : ℕ} {C : RealPacketField Tag F n b} {X : Fin s → RealPacketField Tag F n b}
    (h : ∃ (t : ℕ) (Y : Fin t → FrameAtom C.core) (index : Fin s → Fin t), (∀ e, (Y (index e)).core = (X e).core) ∧
      (∀ e, C.core.realDomain ⊆ (Y e).core.realDomain) ∧ ListedLaw C.core Y)
    (q : ℕ) (r : Space q) :
    ∃ (t : ℕ) (Y : Fin t → FrameAtom (passiveCore C q r)) (index : Fin s → Fin t),
      (∀ e, (Y (index e)).core = passiveCore (X e) q r) ∧
      (∀ e, (passiveCore C q r).realDomain ⊆ (Y e).core.realDomain) ∧ ListedLaw (passiveCore C q r) Y := by
  obtain ⟨t, Y, P, hP, index, same, room, law⟩ := passive_selection h
  exact ⟨t, fun j => passiveFrameAtom (Y j) (P j) (hP j) q r, index, fun e => passiveCore_congr (same e) q r,
    fun j => passive_room (C := C) (P := P j) (by rw [hP j]; exact room j) q r, listedLaw_passive hP law q r⟩

/-- The record of a list of fields passes to the record of the extended list: the hidden list is cut to the frame and
the named members, each the field it names (the frame for the frame), and it keeps the law of a list and the joint
law.
Source: `04-calculus.tex:95–109,185–241,1068–1105,1121–1133`. -/
theorem record_passive (joint : SectionLaw.AnsweredJointLaw) {s : ℕ} {C : RealPacketField Tag F n b}
    {X : Fin s → RealPacketField Tag F n b}
    (h : ∃ (t : ℕ) (Y : Fin t → FrameAtom C.core) (index : Fin s → Fin t), (∀ e, (Y (index e)).core = (X e).core) ∧
      (∀ e, C.core.realDomain ⊆ (Y e).core.realDomain) ∧ ListedLaw C.core Y ∧ JointLaw C.core Y)
    (q : ℕ) (r : Space q) :
    ∃ (t : ℕ) (Y : Fin t → FrameAtom (passiveCore C q r)) (index : Fin s → Fin t),
      (∀ e, (Y (index e)).core = passiveCore (X e) q r) ∧
      (∀ e, (passiveCore C q r).realDomain ⊆ (Y e).core.realDomain) ∧
      ListedLaw (passiveCore C q r) Y ∧ JointLaw (passiveCore C q r) Y := by
  obtain ⟨t, Y, index, same, room, law, -⟩ := h
  obtain ⟨t, Y, P, hP, index, same, room, law⟩ := passive_selection ⟨t, Y, index, same, room, law⟩
  exact ⟨t, fun j => passiveFrameAtom (Y j) (P j) (hP j) q r, index, fun e => passiveCore_congr (same e) q r,
    fun j => passive_room (C := C) (P := P j) (by rw [hP j]; exact room j) q r, listedLaw_passive hP law q r,
    jointLaw_passive joint hP law room q r⟩

#print axioms carries_project
#print axioms readsAtMarks_passive
#print axioms coherence_passive
#print axioms servesRoomsAt_passive
#print axioms serviceRooms_passive
#print axioms roomService_passive
#print axioms finiteListLaw_passive
#print axioms listedLaw_passive
#print axioms jointLaw_passive
#print axioms passive_selection
#print axioms listed_passive
#print axioms record_passive

end Hilbert16.CleanRoom.PassiveLaw
