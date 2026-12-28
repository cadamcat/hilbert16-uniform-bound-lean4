import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.ListLaw
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PassiveListCore
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.SectionJoint
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.OrphanMoves
import Hilbert16.OrdinaryPacketPackages.Passive.Core
/-! # The joint law of a list under a passive extension

A list served over a chart, with a regime, rooms, coherent members and answers, has a joint law.
Under a passive extension the regime extends, the rooms are preimages, the coherence and the
served answers of the members extend, so the extended members have a joint law. The members of a
listed frame are fields, so the image of the members in a served frame is a served frame of fields;
its extension lists the extended members.
Source: `03-separation.tex:78–86,91–112`; `04-calculus.tex:34–77,95–109,223–241,1089–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PassiveLaw

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth

/-- The passive extension of a field with coherent core has a coherent core.
Source: `03-separation.tex:101–103`; `04-calculus.tex:95–99,1089–1144`. -/
def PassiveCoherenceLaw : Prop :=
  ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b),
    Coherent P.core → ∀ (q : ℕ) (r : Space q), Coherent (passiveCore P q r)

/-- A list of fields answered over a served chart has, after a passive extension, a served chart of the extended
context and answers of the extended list, with growth constants depending only on the growth shape.
Source: `03-separation.tex:91–112,132–172,187–205`; `04-calculus.tex:34–77,223–241,1089–1144`. -/
def PassiveServedAnswers : Prop :=
  ∀ {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} (C : RealPacketField Tag F n b)
    (V : ServedChart C.core) (Y : Fin s → FrameAtom C.core) (P : Fin s → RealPacketField Tag F n b)
    (hP : ∀ e, (P e).core = (Y e).core) (G : Fin s → PacketRequest m n k b → ℝ),
    (∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) → ListAnswers V Y G → ∀ (q : ℕ) (r : Space q),
      ∃ (V' : ServedChart (passiveCore C q r)) (G' : Fin s → PacketRequest m (n + q) k (Fin.append b r) → ℝ),
        (∀ e P Q, P.SameGrowthShape Q → G' e P = G' e Q) ∧
          Nonempty (ListAnswers V' (fun e => passiveFrameAtom (Y e) (P e) (hP e) q r) G')

/-- The served data of a listed frame: a regime, the rooms, coherent atoms and answers over a served chart.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,223–241`. -/
def ServedListed {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (X : Fin s → PacketCore Tag F n b) : Prop :=
  ∃ (t : ℕ) (Y : Fin t → FrameAtom C) (index : Fin s → Fin t), (∀ e, (Y (index e)).core = X e) ∧
    (∀ e, C.realDomain ⊆ (Y e).core.realDomain) ∧ Nonempty (PacketRegimeWitness C) ∧ (∀ e, Coherent (Y e).core) ∧
    ∃ (V : ServedChart C) (G : Fin t → PacketRequest m n k b → ℝ), (∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) ∧
      Nonempty (ListAnswers V Y G)

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A served listed frame is listed. -/
theorem ServedListed.listed (joint : SectionLaw.AnsweredJointLaw) {C : PacketCore Tag F n b}
    {X : Fin s → PacketCore Tag F n b} (h : ServedListed C X) : Listed C X := by
  obtain ⟨t, Y, index, same, room, regime, coherent, V, answers⟩ := h
  exact ⟨t, Y, index, same, room, joint C V Y regime room coherent answers⟩

/-- The passive extension of a served list of fields has a joint law. -/
theorem passiveJointLaw_of_answers (joint : SectionLaw.AnsweredJointLaw) (coh : PassiveCoherenceLaw)
    (served : PassiveServedAnswers) {C : RealPacketField Tag F n b} (V : ServedChart C.core)
    (Y : Fin s → FrameAtom C.core) (P : Fin s → RealPacketField Tag F n b) (hP : ∀ e, (P e).core = (Y e).core)
    (regime : Nonempty (PacketRegimeWitness C.core)) (room : ∀ e, C.core.realDomain ⊆ (Y e).core.realDomain)
    (coherent : ∀ e, Coherent (Y e).core)
    (answers : ∃ G : Fin s → PacketRequest m n k b → ℝ, (∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) ∧
      Nonempty (ListAnswers V Y G)) (q : ℕ) (r : Space q) :
    JointLaw (passiveCore C q r) (fun e => passiveFrameAtom (Y e) (P e) (hP e) q r) := by
  obtain ⟨A⟩ := regime
  obtain ⟨G, shape, ⟨X⟩⟩ := answers
  obtain ⟨V', G', shape', answers'⟩ := served C V Y P hP G shape X q r
  refine joint (passiveCore C q r) V' (fun e => passiveFrameAtom (Y e) (P e) (hP e) q r)
    ⟨(passiveRegime_of C A q r).choose⟩ (fun e => ?_) (fun e => ?_) ⟨G', shape', answers'⟩
  · have h : C.core.realDomain ⊆ (P e).core.realDomain := by
      rw [hP e]
      exact room e
    exact passive_room h q r
  · have h : Coherent (P e).core := by
      rw [hP e]
      exact coherent e
    exact coh (P e) h q r

/-- A passive extension keeps the joint law of every raw list whose listed frame is served.
Source: `04-calculus.tex:95–109,223–241,1121–1133`. -/
theorem passiveListedLaw_of_served (joint : SectionLaw.AnsweredJointLaw) (coh : PassiveCoherenceLaw)
    (served : PassiveServedAnswers)
    (before : ∀ {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
      (Y : Fin (d + 1) → RealPacketField Tag F n b), Stage.RawReady Y →
        ServedListed (Y 0).core (fun i => (Y i).core)) :
    ∀ {Tag : Type} {m n k d q : ℕ} {F : FlagSignature m k} {b : Space n}
      (Y : Fin (d + 1) → RealPacketField Tag F n b) (ready : Stage.RawReady Y) (r : Space q),
      JointGrowth.Listed (passiveCore (prepare (Y 0) (ready.1.complex 0)) q r)
        (fun i => passiveCore (prepare (Y i) (ready.1.complex i)) q r) := by
  intro Tag m n k d q F b Y ready r
  obtain ⟨t, Z, index, same, room, regime, coherent, V, G, shape, ⟨X⟩⟩ := before Y ready
  let S : Finset (Fin t) := Finset.univ.image index
  let emb : Fin S.card ↪ Fin t := (S.orderEmbOfFin rfl).toEmbedding
  have pick (j : Fin S.card) : ∃ e, index e = emb j := by
    have h := S.orderEmbOfFin_mem rfl j
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp h
    exact ⟨e, he⟩
  have pos (e : Fin (d + 1)) : ∃ j, emb j = index e := by
    have h : index e ∈ (S : Set (Fin t)) := Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ e))
    rw [← Finset.range_orderEmbOfFin S rfl] at h
    exact h
  let pk : Fin S.card → Fin (d + 1) := fun j => (pick j).choose
  let ps : Fin (d + 1) → Fin S.card := fun e => (pos e).choose
  have hP (j : Fin S.card) : (Y (pk j)).core = (Z (emb j)).core := by
    have h : index (pk j) = emb j := (pick j).choose_spec
    rw [← h]
    exact (same (pk j)).symm
  let C := prepare (Y 0) (ready.1.complex 0)
  have law := passiveJointLaw_of_answers (C := C) joint coh served V (fun j => Z (emb j)) (fun j => Y (pk j)) hP
    regime (fun j => room (emb j)) (fun j => coherent (emb j))
    ⟨fun j => G (emb j), fun j => shape (emb j), ⟨X.select emb⟩⟩ q r
  refine ⟨S.card, fun j => passiveFrameAtom (Z (emb j)) (Y (pk j)) (hP j) q r, ps, fun e => ?_,
    fun j => passive_room (C := C) (P := Y (pk j)) (by rw [hP j]; exact room (emb j)) q r, law⟩
  have h : (Y (pk (ps e))).core = (prepare (Y e) (ready.1.complex e)).core := by
    have hj : emb (ps e) = index e := (pos e).choose_spec
    rw [hP (ps e), hj]
    exact same e
  exact passiveCore_congr h q r

#print axioms ServedListed.listed
#print axioms passiveJointLaw_of_answers
#print axioms passiveListedLaw_of_served

end Hilbert16.CleanRoom.PassiveLaw
