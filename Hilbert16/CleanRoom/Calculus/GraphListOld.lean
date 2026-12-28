import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CombinedOldOperands
import Hilbert16.CleanRoom.Calculus.GraphListRequests
import Hilbert16.CleanRoom.Calculus.SelectedOldOperands
import Hilbert16.CleanRoom.Calculus.StageGraphConsumer
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawGrowthFormation
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.JointLawStoreCut
/-! # The retained old collection for an implicit pullback -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SelectedOldOperands

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {origin : RootCertificate P A} {Tag : Type} {m n k q d s : ℕ}
  {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : StageHistory origin Y B}

private theorem retainedJoint_of_cut (old : SelectedOldOperands H s)
    {U : Set (Space (n + q))} {V : Set (Space k)} (stored : ∀ i, Inside (Y i).core U V)
    (raw : ∀ i, Inside (old.field i).core U V)
    (point : ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ a, B.point (τ a) ∈ productSet U V)
    (law : JointGrowth.Listed (recut (Y 0).core U V (stored 0))
      (Fin.append (fun i => recut (Y i).core U V (stored i))
        (fun i => recut (old.field i).core U V (raw i)))) :
    old.RetainedJoint := by
  have inside (i : Fin (d + 1 + s)) : Inside (old.withStored.field i).core U V := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [old.withStored_field_left] using stored j
    · simpa only [old.withStored_field_right] using raw j
  have same :
      (fun i => recut (old.withStored.field i).core U V (inside i)) =
        Fin.append (fun i => recut (Y i).core U V (stored i))
          (fun i => recut (old.field i).core U V (raw i)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact recut_congr (congrArg RealPacketField.core (old.withStored_field_left j)) _
    · rw [Fin.append_right]
      exact recut_congr (congrArg RealPacketField.core (old.withStored_field_right j)) _
  have base : old.withStored.field 0 = Y 0 := by
    rw [show (0 : Fin (d + 1 + s)) = Fin.castAdd s 0 from Fin.ext rfl, old.withStored_field_left]
  refine ⟨U, V, inside, point, ?_⟩
  rw [recut_congr (congrArg RealPacketField.core base) (inside 0), same]
  exact law

/-- A joint formation of the selected fields supplies the old list on its common cut.
Source: `04-calculus.tex:191–241,1068–1087`. -/
theorem retainedJoint_of_formed (old : SelectedOldOperands H s)
    (formed : JointGrowth.JointlyFormed Y B old.formula old.field) : old.RetainedJoint := by
  obtain ⟨_, _, U, V, stored, raw, point, law⟩ := formed
  exact retainedJoint_of_cut old stored raw point law.listed

/-- A separately formed list can serve the selected operands when they
have the same actual recut cores on its returned product room.
Source: 04-calculus.tex:95–109,191–241,1068–1087. -/
theorem retainedJoint_of_formed_recuts (old : SelectedOldOperands H s)
    {Q : Fin s → RealPacketField Tag F (n + q) (Fin.append b u)}
    {U : Set (Space (n + q))} {V : Set (Space k)}
    (stored : ∀ i, Inside (Y i).core U V) (formed : ∀ i, Inside (Q i).core U V)
    (selected : ∀ i, Inside (old.field i).core U V)
    (point : ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ a, B.point (τ a) ∈ productSet U V)
    (law : JointGrowth.Listed (recut (Y 0).core U V (stored 0))
      (Fin.append (fun i => recut (Y i).core U V (stored i))
        (fun i => recut (Q i).core U V (formed i))))
    (same : ∀ i, recut (old.field i).core U V (selected i) = recut (Q i).core U V (formed i)) :
    old.RetainedJoint := by
  apply retainedJoint_of_cut old stored selected point
  rw [funext same]
  exact law

/-- A sublist of an already retained collection can reuse any of its stored slots
or raw operands, in any requested order and with repetitions.
Source: `04-calculus.tex:191–241,943–953,1068–1087`. -/
theorem RetainedJoint.select {t : ℕ} {whole : SelectedOldOperands H t} (kept : whole.RetainedJoint)
    (old : SelectedOldOperands H s) (pick : Fin s → Fin (d + 1 + t))
    (same : ∀ i, old.field i = whole.withStored.field (pick i)) : old.RetainedJoint := by
  obtain ⟨U, V, room, points, law⟩ := kept
  let index : Fin (d + 1 + s) → Fin (d + 1 + t) := Fin.addCases (Fin.castAdd t) pick
  have exactField (i : Fin (d + 1 + s)) : old.withStored.field i = whole.withStored.field (index i) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [old.withStored_field_left, show index (Fin.castAdd s j) = Fin.castAdd t j from Fin.addCases_left j,
        whole.withStored_field_left]
    · rw [old.withStored_field_right, show index (Fin.natAdd (d + 1) j) = pick j from Fin.addCases_right j]
      exact same j
  let fits (i : Fin (d + 1 + s)) : Inside (old.withStored.field i).core U V :=
    (congrArg RealPacketField.core (exactField i)).symm ▸ room (index i)
  have cores : (fun i => recut (old.withStored.field i).core U V (fits i)) =
      (fun j => recut (whole.withStored.field j).core U V (room j)) ∘ index := by
    funext i
    exact recut_congr (congrArg RealPacketField.core (exactField i)) (fits i)
  have zero : index 0 = 0 := by
    rw [show (0 : Fin (d + 1 + s)) = Fin.castAdd s 0 from Fin.ext rfl]
    exact (Fin.addCases_left (0 : Fin (d + 1))).trans (Fin.ext rfl)
  refine ⟨U, V, fits, points, ?_⟩
  rw [congrFun cores 0, Function.comp_apply, zero, cores]
  exact law.select index

/-- Choose the recut retained frame and its datums before making a finite request of the
whole old stack. The index records precisely the stored slots followed by the operands.
Source: `04-calculus.tex:46–77,210–241,839–855,1068–1087`. -/
theorem retained_requests (old : SelectedOldOperands H s) (h : old.RetainedJoint) :
    ∃ (U : Set (Space (n + q))) (V : Set (Space k))
      (inside : ∀ i, Inside (old.withStored.field i).core U V)
      (r : ℕ) (X : Fin r → FrameAtom (recut (old.withStored.field 0).core U V (inside 0)))
      (index : Fin (d + 1 + s) → Fin r) (D : JointGrowth.DatumFamily X),
      (∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ a, B.point (τ a) ∈ productSet U V) ∧
      (∀ i, (X (index i)).core = recut (old.withStored.field i).core U V (inside i)) ∧
      (∀ i, JointGrowth.DatumReceipts (D i)) ∧
      ∀ R, Nonempty (JointGrowth.RequestSelection D R) := by
  obtain ⟨U, V, inside, cofinal, r, X, index, same, _, law⟩ := h
  obtain ⟨D, receipts, requests⟩ := law.select
  exact ⟨U, V, inside, r, X, index, D, cofinal, same, receipts, requests⟩

/-- With no extra operands the stored history supplies the entire retained old list.
Source: `04-calculus.tex:210–241,943–953`. -/
theorem retainedJoint_empty (old : SelectedOldOperands H 0) : old.RetainedJoint := by
  let C := (Y 0).core
  have room : Inside C C.ordinaryDomain C.freeDomain :=
    ⟨C.ordinaryDomain_open, C.ordinary_contains, C.freeDomain_open, fun x h =>
      (C.real_domain_product x).mpr h⟩
  have points (a : ℕ) : B.point a ∈ productSet C.ordinaryDomain C.freeDomain :=
    (C.real_domain_product _).mp (B.admissible a)
  obtain ⟨stored, list⟩ := H.ready.raw.cuttable B C.ordinaryDomain C.freeDomain room points
  let raw (i : Fin 0) : Inside (old.field i).core C.ordinaryDomain C.freeDomain := i.elim0
  refine retainedJoint_of_cut old stored raw ⟨id, strictMono_id, points⟩ ?_
  have append :
      Fin.append (fun i => recut (Y i).core C.ordinaryDomain C.freeDomain (stored i))
        (fun i => recut (old.field i).core C.ordinaryDomain C.freeDomain (raw i)) =
      (fun i => recut (Y i).core C.ordinaryDomain C.freeDomain (stored i)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => j.elim0) i
    rw [Fin.append_left, show Fin.castAdd 0 j = j from Fin.ext rfl]
  rw [append]
  exact list.listed

/-- A requested list of existing slots reads the old joint law at the given indices,
including repeated slots. Source: `04-calculus.tex:210–241,943–953,1068–1087`. -/
theorem retainedJoint_of_stored (old : SelectedOldOperands H s)
    (index : Fin s → Fin (d + 1)) (same : ∀ i, old.field i = Y (index i)) : old.RetainedJoint := by
  let C := (Y 0).core
  have room : Inside C C.ordinaryDomain C.freeDomain :=
    ⟨C.ordinaryDomain_open, C.ordinary_contains, C.freeDomain_open, fun x h =>
      (C.real_domain_product x).mpr h⟩
  have points (a : ℕ) : B.point a ∈ productSet C.ordinaryDomain C.freeDomain :=
    (C.real_domain_product _).mp (B.admissible a)
  obtain ⟨stored, list⟩ := H.ready.raw.cuttable B C.ordinaryDomain C.freeDomain room points
  let raw (i : Fin s) : Inside (old.field i).core C.ordinaryDomain C.freeDomain :=
    (congrArg RealPacketField.core (same i)).symm ▸ stored (index i)
  refine retainedJoint_of_cut old stored raw ⟨id, strictMono_id, points⟩ ?_
  let cut i := recut (Y i).core C.ordinaryDomain C.freeDomain (stored i)
  have exactList : cut ∘ Fin.addCases id index =
      Fin.append cut (fun i => recut (old.field i).core C.ordinaryDomain C.freeDomain (raw i)) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Function.comp_apply, Fin.addCases_left, Fin.append_left, id_eq]
    · rw [Function.comp_apply, Fin.addCases_right, Fin.append_right]
      exact (recut_congr (congrArg RealPacketField.core (same i)) (raw i)).symm
  rw [← exactList]
  exact (list.select (Fin.addCases id index)).listed

/-- The old joint law already contains any finite list of base formulas in their
requested order. Source: `04-calculus.tex:210–241,1068–1087`. -/
theorem retainedJoint_of_base (old : SelectedOldOperands H s)
    (index : Fin s → Fin (d + 1)) (same : ∀ i, old.formula i = PacketFormula.base (index i)) :
    old.RetainedJoint := by
  apply retainedJoint_of_stored old index
  intro i
  apply Option.some.inj
  calc
    some (old.field i) = H.packet (old.formula i) := Option.some_get (old.interpreted i)
    _ = some (Y (index i)) := by rw [same i]; rfl

/-- One extra operand uses its own joint formation with the stored slots.
Source: `04-calculus.tex:191–241,1068–1087`. -/
theorem retainedJoint_single (old : SelectedOldOperands H 1) : old.RetainedJoint := by
  let C := (old.field 0).core
  obtain ⟨_, ⟨stored, list⟩, _⟩ := old.result 0
  have room : Inside C C.ordinaryDomain C.freeDomain :=
    ⟨C.ordinaryDomain_open, C.ordinary_contains, C.freeDomain_open, fun x h =>
      (C.real_domain_product x).mpr h⟩
  have same (i : Fin 1) : (old.field i).core = C :=
    congrArg (fun j => (old.field j).core) (Subsingleton.elim i 0)
  let raw (i : Fin 1) : Inside (old.field i).core C.ordinaryDomain C.freeDomain :=
    (same i).symm ▸ room
  obtain ⟨N, late⟩ := Filter.eventually_atTop.1 old.real_values_on_common_tail
  refine retainedJoint_of_cut old stored raw ⟨fun a => N + a, ?_, ?_⟩ ?_
  · intro a a' lt
    exact Nat.add_lt_add_left lt N
  · intro a
    exact (C.real_domain_product _).mp ((late (N + a) (by omega) 0).1)
  · have out (i : Fin 1) : recut (old.field i).core C.ordinaryDomain C.freeDomain (raw i) = C :=
      (recut_congr (same i) (raw i)).trans (recut_self C room)
    rw [show (fun i => recut (old.field i).core C.ordinaryDomain C.freeDomain (raw i)) =
      fun _ => C from funext out, Fin.append_right_eq_snoc]
    exact list.listed

#print axioms retainedJoint_of_formed
#print axioms retainedJoint_of_formed_recuts
#print axioms RetainedJoint.select
#print axioms retained_requests
#print axioms retainedJoint_empty
#print axioms retainedJoint_of_stored
#print axioms retainedJoint_of_base
#print axioms retainedJoint_single

end Hilbert16.CleanRoom.SelectedOldOperands
