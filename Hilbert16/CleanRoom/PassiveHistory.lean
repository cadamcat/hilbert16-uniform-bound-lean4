import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
/-! # Exogenous readings along the actual history of a chart

The suffix ending at any given stage reads through every retained
position. Its ordinary arities come from the same history.
Source: `05-elimination.tex:48–58,84–98,254–269,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U V E : Endpoint source}

def Retained (U E : Endpoint source) (xs : List Instruction) : Prop :=
  ∃ h : U.Earlier E, Follows Instruction.fits xs U.n E.n ∧
    ∀ i j, Follows Instruction.keeps xs i j → i.valid U.n U.k →
      j.valid E.n E.k ∧ ∀ x, i.read (U.inputAt E h x) = j.read x

theorem Retained.refl (E : Endpoint source) : E.Retained E [] := by
  refine ⟨Or.inl rfl, rfl, ?_⟩
  intro i j eq valid
  change i = j at eq
  subst j
  rw [inputAt_refl (X := E) (Or.inl rfl)]
  exact ⟨valid, fun _ => rfl⟩

theorem Retained.append {xs : List Instruction} (old : U.Retained V xs)
    {ins : Instruction} (last : V.Earlier E) (size : ins.fits V.n E.n)
    (read : ins.Reads (V.inputAt E last)) : U.Retained E (xs ++ [ins]) := by
  obtain ⟨prior, fit, through⟩ := old
  refine ⟨prior.trans last, (follows_append _ _ _ _ _).mpr ⟨V.n, fit,
    (follows_single _ _ _ _).mpr size⟩, ?_⟩
  intro i j path valid
  obtain ⟨l, hi, hj⟩ := (follows_append _ _ _ _ _).mp path
  obtain ⟨middle, eq₁⟩ := through i l hi valid
  obtain ⟨ok, eq₂⟩ := read l j ((follows_single _ _ _ _).mp hj) middle
  rw [inputAt_trans prior last]
  exact ⟨ok, fun x => (eq₁ _).trans (eq₂ x)⟩

def RetainedSuffixes (E : Endpoint source) : Prop :=
  ∀ U : Endpoint source, U.Earlier E → U.Retained E (E.instructions.drop U.instructions.length)

theorem RetainedSuffixes.append (old : V.RetainedSuffixes)
    (ins : Instruction) (f : Space (E.n + E.k) → Space (V.n + V.k)) (s : ℕ → ℕ)
    (path : E.path = Position.append V V.path ins f s)
    (size : ins.fits V.n E.n) (read : ins.Reads f) : E.RetainedSuffixes := by
  obtain ⟨last, eq, _⟩ := at_last_step path
  intro D h
  rcases h with rfl | ⟨p, hp, rfl⟩
  · rw [List.drop_length]
    exact .refl _
  have prior : p.before.Earlier V := by
    rw [path, Position.append, List.mem_append] at hp
    rcases hp with earlier | final
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp earlier
      exact before_earlier hq
    · obtain rfl := List.mem_singleton.mp final
      exact Or.inl rfl
  have le : p.before.instructions.length ≤ V.instructions.length := by
    simp only [instructions, List.length_map]
    rcases prior with same | ⟨q, hq, he⟩
    · rw [same]
    · rw [← he]
      exact (V.ordered.length_before hq).le
  have appended : E.instructions = V.instructions ++ [ins] := by
    simp [instructions, path, Position.append, Function.comp_def]
  rw [appended, List.drop_append_of_le_length le]
  exact (old _ prior).append last size (eq.symm ▸ read)

theorem retained_suffixes (E : Endpoint source) : E.RetainedSuffixes := by
  rcases E with ⟨Tag, m, k, n, d, G, c, Y, B, ⟨free, H⟩⟩
  change H.endpoint.RetainedSuffixes
  induction H with
  | start O h =>
    intro U earlier
    rcases earlier with rfl | ⟨p, hp, _⟩
    · rw [List.drop_length]
      exact .refl _
    · change p ∈ ([] : List (Position _ _)) at hp
      cases hp
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    let s (a : ℕ) := a + (Stage.store_tail Y B f ok r can).choose
    exact ih.append (.absorb f) id s rfl rfl (Instruction.reads_id (fun _ _ h => h))
  | move H M _ _ ih =>
    refine ih.append M.instruction (M.input k) id rfl ?_ ?_
    · cases M with
      | affine | «section» => exact ⟨rfl, rfl⟩
      | passive => rfl
    · cases M with
      | affine => exact Instruction.reads_affine _ _ _
      | «section» => exact Instruction.reads_section _
      | passive => exact Instruction.reads_passive _
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ _ ih =>
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    exact ih.append (.solve b u idx) J.input s rfl ⟨rfl, rfl⟩
      (Instruction.reads_solve b u idx J.2.1.value)
  | adjust H _ _ _ _ ih =>
    exact ih.append .adjust id id rfl rfl (Instruction.reads_id (fun _ _ h => h))
  | narrow H U W _ _ ih =>
    exact ih.append (.narrow U W) id id rfl rfl (Instruction.reads_id (fun _ _ h => h))
  | subsequence H s _ ih =>
    exact ih.append .select id s rfl rfl (Instruction.reads_id (fun _ _ h => h))

#print axioms retained_suffixes

end Hilbert16.CleanRoom.Endpoint
