import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffineAnswers
import Hilbert16.CleanRoom.AffineCoherence
import Hilbert16.CleanRoom.AffineServed
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.FrameMembers
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PassiveServed
import Hilbert16.CleanRoom.Tools.JointLawAffineFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Taylor
import Hilbert16.OrdinaryPacketPackages.Affine.Anchors
import Hilbert16.OrdinaryPacketPackages.Affine.Coherence
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.LabelGrowth
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
import Hilbert16.RequestRooms.AngularRooms
/-! # The law of a list under an affine change

The law of a list over a served chart passes to the law of the list of the affine changes over the affine served chart,
in the preimage of the neighbourhood and at the same order. The service of the rooms passes as the service of the frame
does, with the depth of the old chart read through the affine change of inputs. The slow backgrounds pass through the
change, the raw functions keep their terminal marks and their germs at the marks, the trees keep their children, so the
members stay pruned at their zero prefixes, the coherence holds at the same order (`coherence_affine`) and the answers
pass (`affineAnswers`). A regime of the frame passes along the inversely carried points.
Source: `02-flags.tex:305–336,581–697`; `03-separation.tex:91–147,276–277`;
`04-calculus.tex:34–77,90–158,223–241,407–429,494–537,663–713,1068–1105,1089–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.AffineListed

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.PassiveLaw Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b c : Space n} (L : Space n ≃L[ℝ] Space n)

/-! ### Marks, germs and trees -/

theorem terminalMarksFree_affine {K : PacketAtlas Tag F n b} (h : TerminalMarksFree K) :
    TerminalMarksFree (affineAtlas b c L K) := by
  intro sign ν ρ t
  obtain ⟨ρ', ht, hd, hv⟩ := h sign ν ρ t
  exact ⟨ρ', ht, congrArg (fun D => complexAffinePacketInput k b c L ⁻¹' D) hd,
    congrArg (fun f => fun x => f (complexAffinePacketInput k b c L x)) hv⟩

theorem zeroPrefixPruned_affine {K : PacketCore Tag F n b} (h : ZeroPrefixPruned K) :
    ZeroPrefixPruned (affineCore b c L K) := h

theorem sameGermAt_affine {g : LiftedFunction Tag (n + k)} {t t' : Tag} {y : ComplexSpace (n + k)}
    (h : SameGermAt g t t' (complexAffinePacketInput k b c L y)) : SameGermAt (affinePull b c L g) t t' y := by
  intro ρ
  obtain ⟨ρ', hρ'⟩ := h (oldRepresentativeAt b c L ρ rfl)
  exact ⟨⟨ρ'.representative, ρ'.contains, ρ'.same_lift⟩,
    hρ'.comp_tendsto ((continuous_complexAffinePacketInput b c L).tendsto y)⟩

theorem sameGerms_affine {K : PacketCore Tag F n b} {sign : Bool} {j : Fin m} {t t' : Tag}
    {y : ComplexSpace (n + k)} (h : SameGerms K sign j t t' (complexAffinePacketInput k b c L y)) :
    SameGerms (affineCore b c L K) sign j t t' y where
  raw α hα := sameGermAt_affine L (h.raw α hα)
  backgroundRaw l α hα := sameGermAt_affine L (h.backgroundRaw l α hα)
  background l := sameGermAt_affine L (h.background l)
  logarithm l := sameGermAt_affine L (h.logarithm l)

/-! ### Families carried by the inverse change -/

theorem back_sourcePath {W : PacketRequest m n k c} (T : PacketTest F n c W) (t : ℝ) :
    affinePacketInput k b c L (packetRealSourcePath T t) = packetRealSourcePath (pullPacketTest c b L.symm T) t :=
  affinePacketInput_append L _ _

theorem carries_back {C : PacketCore Tag F n b} {V : ServedChart C} {W : PacketRequest m n k c} {ι : Type}
    {A : ControlledPacketTests F c W ι} (h : (affineServedChart (c := c) L V).carrier.Carries A) :
    V.carrier.Carries (pullControlled c b L.symm A) := by
  have h' := (affineServedChart (c := c) L V).carrier_carries.mp h
  refine V.carrier_carries.mpr ⟨fun i => h'.tuned i, fun i => h'.side_power i, fun i t ht => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h'.references i t ht
    have hs := back_sourcePath (b := b) L (A.test i) t
    change affinePacketInput k b c L (packetRealSourcePath (A.test i) t) ∈ V.chart.realDomain at h1
    change (A.test i).path.referenceBackground t =
      V.chart.realBackgroundFunction (affinePacketInput k b c L (packetRealSourcePath (A.test i) t)) at h2
    rw [hs] at h1 h2
    exact ⟨h1, h2⟩
  · obtain ⟨T⟩ := h'.taylor
    exact ⟨affinePullTaylorControl (c := b) L.symm A V.chart.firstBand V.chart.firstBand_zero _ T⟩

/-- A scalar read at the marks of a served chart is read at the marks of the affine served chart.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:95–109,141–158,223–241,663–694,927–939`. -/
theorem readsAtMarks_affine {C : PacketCore Tag F n b} (V : ServedChart C) {K : PacketCore Tag F n b}
    (h : ReadsAtMarks V.carrier V.mark K) :
    ReadsAtMarks (affineServedChart (c := c) L V).carrier V.mark (affineCore b c L K) := by
  intro W ι A hrooms hcarry seed
  obtain ⟨far, hfar, hsame⟩ := h (pullControlled c b L.symm A) hrooms (carries_back L hcarry)
    fun i => backFlagEvaluation L (seed i)
  refine ⟨far, hfar, fun i sign j z hz hready => ?_⟩
  have g := hsame i sign j z hz hready
  have e : ((pullControlled c b L.symm A).test i).input z = complexAffinePacketInput k b c L ((A.test i).input z) :=
    (backTest_input (b := b) L (A.test i) z).symm
  rw [e] at g
  exact sameGerms_affine L g

/-! ### The service of the rooms -/

/-- The depth of the old chart below the real ray, read through the affine change of inputs. -/
def affineDepth {K : PacketCore Tag F n b} (d : RayDepth K) : RayDepth (affineCore b c L K) where
  value P t x := d.value P t (affinePacketInput k b c L x)
  continuous P tuned := by
    have hmap : Continuous fun x : ℝ × Space (n + k) => (x.1, affinePacketInput k b c L x.2) :=
      continuous_fst.prodMk ((affinePacketInput_continuous b c L).comp continuous_snd)
    refine (d.continuous P tuned).comp hmap.continuousOn fun x hx l => ?_
    change 0 < affinePacketInput k b c L x.2 (Fin.natAdd n l)
    rw [affinePacketInput_free]
    exact hx l

section Rooms

variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}

theorem servesRoomsAt_affine {K : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {depth : RayDepth K}
    {jets : ℕ} {W : PacketRequest m n k c} {side lead : ℝ}
    (h : ServesRoomsAt K mark order power near depth jets (pushRequest b c L W) side lead) :
    ServesRoomsAt (affineCore b c L K) mark order power (complexAffineOrdinary b c L ⁻¹' near)
      (affineDepth L depth) jets W side lead := by
  intro n₁ b₁ R₁ ι A hside hjoin hjet htaylor hrooms hexplicit inner hinner hpower near' X hnear hlarger hanchor
  obtain ⟨far, hfar, D, hD, hserve⟩ := h A hside hjoin hjet htaylor hrooms hexplicit inner hinner hpower
    (X.affineHalf L) (by rintro _ ⟨y, hy, rfl⟩; exact hnear hy)
    (by
      rintro _ ⟨y, hy, rfl⟩
      change complexAffineOrdinary c b L.symm (complexAffineOrdinary b c L y) ∈ W.ordinary.larger
      rw [complexAffineOrdinary_left_inv]
      exact hlarger hy)
    hanchor
  refine ⟨⟨far.comparisons ++ (rateGapThreshold A).comparisons⟩, fun e he => ?_, D, hD, fun κ index hserved => ?_⟩
  · rcases List.mem_append.mp he with he | he
    · exact hfar e he
    · exact (rateGapThreshold_shape A he).1
  obtain ⟨S, hbounds, hstart, hlead⟩ := hserve κ index (fun a => servedWith_affineHalf L (far := far) (hserved a))
  obtain ⟨p, hside', hp⟩ := S.angular
  obtain ⟨Sv, hSv⟩ := FrameServing.exists_ofMembers X index hside' S.actual.commonBound_positive
    (affineMember L S hlarger hp) (fun a => ready_append_right (hserved a).1) (S.growth * affineInputBound L k)
    (mul_pos S.growth_pos (lt_of_lt_of_le zero_lt_one (one_le_affineInputBound L k)))
    (fun a ρ => affine_grows L S a ρ)
  have hsource (a : κ) (u : ℝ) : affinePacketInput k b c L
      (packetRealSourcePath (affineMember L S hlarger hp a).test u) = packetRealSourcePath (S.actual.test a) u :=
    affineMemberTest_source L (range := affine_room_range L S hlarger a) (start := affine_room_start L S a)
      (affine_room_reference L S a) u
  refine ⟨Sv, ⟨fun a => ?_, fun a => ?_, fun a u hu => ?_, fun a sign j hj u hu => ?_⟩, fun a => ?_,
    fun step hs a hl => ?_⟩
  · rw [hSv a]
    exact hbounds.weight a
  · rw [hSv a]
    exact hbounds.buffer a
  · rw [hSv a] at hu ⊢
    show 0 < depth.value (S.actual.test a).path.freeLog u
      (affinePacketInput k b c L (packetRealSourcePath (affineMember L S hlarger hp a).test u))
    rw [hsource a u]
    exact hbounds.positive a u hu
  · rw [hSv a] at hu ⊢
    show ((S.actual.test a).geometry.room sign j).lower u ≤ -(min (1 / (S.actual.test a).path.rate j u)
      (depth.value (S.actual.test a).path.freeLog u
        (affinePacketInput k b c L (packetRealSourcePath (affineMember L S hlarger hp a).test u))) / D)
    rw [hsource a u]
    exact hbounds.first a sign j hj u hu
  · rw [hSv a]
    exact hstart a
  · rw [hSv a]
    exact hlead step hs a (leadsBy_affineHalf L (far := far) hl)

theorem servesRoomsWith_affine {K : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {depth : RayDepth K}
    {jets : ℕ} {W : PacketRequest m n k c}
    (h : ServesRoomsWith K mark order power near depth jets (pushRequest b c L W)) :
    ServesRoomsWith (affineCore b c L K) mark order power (complexAffineOrdinary b c L ⁻¹' near)
      (affineDepth L depth) jets W := by
  obtain ⟨lead, hlead, hall⟩ := h
  refine ⟨lead, hlead, fun W' same below => ?_⟩
  obtain ⟨side, hs⟩ := hall (pushRequest b c L W') (sameBeforeCeiling_push L same) below
  exact ⟨side, servesRoomsAt_affine L (W := W') hs⟩

end Rooms

theorem serviceRooms_affine {K : PacketCore Tag F n b} (V : ServedChart K) {near : Set (ComplexSpace n)}
    (h : ServiceRooms V near) :
    ServiceRooms (affineServedChart (c := c) L V) (complexAffineOrdinary b c L ⁻¹' near) := by
  obtain ⟨depth, ceiling, positive, all⟩ := h
  refine ⟨affineDepth L depth, ceiling, positive, fun T => ?_⟩
  obtain ⟨jets, hT⟩ := all T
  exact ⟨jets, fun p low high W jet taylor below => servesRoomsWith_affine L (hT p low high (pushRequest b c L W) jet taylor below)⟩

theorem slowBackgroundsIn_affine {K : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {J : ℕ}
    (h : SlowBackgroundsIn K near J) :
    SlowBackgroundsIn (affineCore b c L K) (complexAffineOrdinary b c L ⁻¹' near) J := by
  obtain ⟨jets, hall⟩ := h
  refine ⟨jets, ?_⟩
  intro n₁ b₁ R₁ ι A hj ht htuned O box hbox hsub hrange hslow
  obtain ⟨M, H, hM, hfar, hbound⟩ := hall A hj ht htuned (O.affineHalf L) (complexAffineOrdinary b c L '' box)
    (hbox.image (complexAffineOrdinary_continuous b c L)) (by rintro _ ⟨y, hy, rfl⟩; exact hsub hy)
    (fun i z hz => mem_image_of_mem _ (hrange i (interpolationStrip_half O.width_positive hz))) (hslow.affineHalf L)
  refine ⟨M, H, hM, hfar, fun i lower t hlt hcut hstart hray hready l a ha => ?_⟩
  have hb := hbound i lower t hlt hcut hstart hray hready l a ha
  have e : (fun s : ℝ => K.realBackgroundFunction
      (freePathInput (A.test i).path ((O.affineHalf (b := b) L).reference i) s) l) =
      fun s => (affineCore b c L K).realBackgroundFunction (freePathInput (A.test i).path (O.reference i) s) l := by
    funext s
    exact congrArg (fun x => K.realBackgroundFunction x l) (freePathInput_affine L _ _ s).symm
  rw [e] at hb
  exact hb

theorem roomService_affine {K : PacketCore Tag F n b} (V : ServedChart K) {near : Set (ComplexSpace n)}
    (h : RoomService V near) :
    RoomService (affineServedChart (c := c) L V) (complexAffineOrdinary b c L ⁻¹' near) where
  neighbourhood := realNeighbourhood_affine L h.neighbourhood
  slow J := slowBackgroundsIn_affine L (h.slow J)
  rooms := serviceRooms_affine L V h.rooms

/-! ### The law of a list -/

section Law

variable {C : PacketCore Tag F n b} {v : ℕ}

/-- The law of a finite list passes to the list of the affine changes over the affine served chart. -/
theorem finiteListLaw_affine {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
    {Y : Fin v → FrameAtom C} (h : FiniteListLaw V near order Y) :
    FiniteListLaw (affineServedChart (c := c) L V) (complexAffineOrdinary b c L ⁻¹' near) order
      (fun e => affineFrameAtom L (Y e)) where
  service := roomService_affine L V h.service
  background_marks l := terminalMarksFree_affine L (h.background_marks l)
  marks e := terminalMarksFree_affine L (h.marks e)
  reads := ⟨readsAtMarks_affine L V h.reads.1, fun e => readsAtMarks_affine L V (h.reads.2 e)⟩
  coherent e := coherence_affine L (h.coherent e)
  answered := by
    obtain ⟨G, shape, ⟨X⟩⟩ := h.answered
    exact ⟨fun e Q => pulledGrowth c L Q (G e (pushRequest b c L Q)), pulledGrowth_shape L shape,
      ⟨affineAnswers L X⟩⟩
  inside e := preimage_mono (h.inside e)
  zero_pruned e := zeroPrefixPruned_affine L (h.zero_pruned e)

/-- The law of a list passes to the list of the affine changes, over the affine change of the frame.
Source: `04-calculus.tex:34–77,95–134,223–241,1068–1105,1089–1144`. -/
theorem listedLaw_affine {Y : Fin v → FrameAtom C} (h : ListedLaw C Y) :
    ListedLaw (affineCore b c L C) (fun e => affineFrameAtom L (Y e)) := by
  obtain ⟨V, near, order, law, rooms, regime, c₀, hc₀⟩ := h
  obtain ⟨A⟩ := regime
  exact ⟨affineServedChart (c := c) L V, _, order, finiteListLaw_affine L law, serviceRooms_affine L V rooms,
    ⟨pushRegime b c L A⟩, c₀, congrArg (affineCore b c L) hc₀⟩

end Law

#print axioms readsAtMarks_affine
#print axioms servesRoomsAt_affine
#print axioms roomService_affine
#print axioms finiteListLaw_affine
#print axioms listedLaw_affine

end Hilbert16.CleanRoom.AffineListed
