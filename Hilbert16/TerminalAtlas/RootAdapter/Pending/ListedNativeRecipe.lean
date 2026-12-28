import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalList
import Hilbert16.CleanRoom.Calculus.CanonicalStart
import Hilbert16.CleanRoom.Calculus.ListedLawRules
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticLeaf
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.PassivePrimitiveRebuild
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FramePolynomial.Atom
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipeReplays
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveCohortSelection
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RecipePrimitiveLeaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptReplayBounds
/-! # Evaluate a finite recipe over its selected original members

The list already contains the native primitive cores. The polynomial
and ordinary operations retain these members and preserve their
occurrences while evaluating the displayed formula.
Source: `04-calculus.tex:95–127,185–354,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.FramePolynomial Hilbert16.PacketCalculus Joint JointGrowth CanonicalList

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {K : RealPacketField (FlagLift F) F n b}

/-- Cutting a primitive keeps its table and hence the same native
replay at every projected input. -/
theorem NativeRecipeReplay.of_table {a : ℕ} {kernel : ScalarKernel a}
    {model : PrimitiveCertificate kernel} {input : PrimitiveFlagMap model C} {word : List (Fin a)}
    {w next : PrimitiveOccurrence model input word} (h : NativeRecipeReplay w) (same : next.table = w.table) :
    NativeRecipeReplay next := by
  intro P B S free eligible D maps scales sub strict references replay arguments slice
  have result := @h P B S free eligible D maps scales sub strict references replay arguments slice
  rw [same]
  exact result

/-- A member realizes the recipe with the native replay of each
primitive occurrence retained. -/
def NativeRealization (L : PacketCore (FlagLift F) F n b) (f : RootExpression C) (Q : PacketCore (FlagLift F) F n b) : Prop :=
  ∃ w : Occurrences (FlagLift F) f, RealizesAt f w Q ∧
    (∀ x ∈ Q.realDomain, Q.realFunction x = (f.eval x : ℂ)) ∧
    L.realDomain ⊆ Q.realDomain ∧
      ∀ j : PrimitiveLeaves f, NativeRecipeReplay (primitiveLeaf f Q w j).occurrence

/-- The extension of a list over a fixed original library. All old
members remain available to the remaining operations. -/
def ExtendsNative {v₀ : ℕ} (T₀ : Fin v₀ → FrameAtom K.core)
    (property : PacketCore (FlagLift F) F n b → Prop) : Prop :=
  ∀ {v : ℕ} (T : Fin v → FrameAtom K.core), Extends T₀ T → ListedLaw K.core T →
    ∃ (v' : ℕ) (T' : Fin v' → FrameAtom K.core) (out : Fin v'),
      Extends T T' ∧ ListedLaw K.core T' ∧ property (T' out).core

private theorem native_family {v₀ v s : ℕ} {T₀ : Fin v₀ → FrameAtom K.core}
    (member : Fin s → PacketCore (FlagLift F) F n b → Prop)
    (append : ∀ i, ExtendsNative T₀ (member i)) (T : Fin v → FrameAtom K.core)
    (initial : Extends T₀ T) (law : ListedLaw K.core T) :
    ∃ (v' : ℕ) (T' : Fin v' → FrameAtom K.core) (slot : Fin s → Fin v'),
      Extends T T' ∧ ListedLaw K.core T' ∧ ∀ i, member i (T' (slot i)).core := by
  induction s generalizing v with
  | zero =>
    exact ⟨v, T, Fin.elim0, Extends.refl T, law, fun i => i.elim0⟩
  | succ s ih =>
    obtain ⟨v₁, T₁, slot, ext₁, law₁, selected₁⟩ :=
      ih (fun i => member i.castSucc) (fun i => append i.castSucc) T initial law
    obtain ⟨v₂, T₂, out, ⟨keep, same⟩, law₂, selected₂⟩ :=
      append (Fin.last s) T₁ (initial.trans ext₁) law₁
    refine ⟨v₂, T₂, Fin.snoc (fun i => keep (slot i)) out, ext₁.trans ⟨keep, same⟩, law₂, ?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => rwa [Fin.snoc_last]
    | cast i =>
      rw [Fin.snoc_castSucc, same]
      exact selected₁ i

private theorem native_of_ordinary {v₀ : ℕ} {T₀ : Fin v₀ → FrameAtom K.core}
    (f : RootExpression C) (plain : IsEmpty (PrimitiveLeaves f))
    (extend : Extension (FlagLift F) K f) (source : Certified (FlagLift F) K.core f) :
    ExtendsNative T₀ (NativeRealization K.core f) := by
  intro v T _ law
  have view := law
  obtain ⟨_, _, _, _, _, _, context, same⟩ := view
  obtain ⟨v', T', out, retained, law', w, realizes, value, covers⟩ :=
    extend source T law context same
  exact ⟨v', T', out, retained, law', w, realizes, value, covers, fun j => (plain.false j).elim⟩

/-- The selected native operands of a recipe appear in the original
list, possibly on smaller rooms. Each uses the original table. -/
def SelectedNativeMembers {v : ℕ} (T : Fin v → FrameAtom K.core)
    (f : RootExpression C) (old : PacketCore (FlagLift F) F n b) (w : Occurrences (FlagLift F) f) : Prop :=
  ∀ j : PrimitiveLeaves f,
    let L := primitiveLeaf f old w j
    ∃ (i : Fin v) (next : PrimitiveOccurrence L.model L.input L.word),
      next.table = L.occurrence.table ∧ next.Realizes (T i).core ∧ K.core.realDomain ⊆ (T i).core.realDomain

/-- A recipe with its native operands already selected in the original
list has a realization over every extension of that list. -/
theorem extend_originalNativeRecipe {v₀ : ℕ} (T₀ : Fin v₀ → FrameAtom K.core)
    (joint : JointOfListed K.core)
    (scales : ∀ x ∈ K.core.realDomain, K.scale x = C.scale x)
    (f : RootExpression C) (old : PacketCore (FlagLift F) F n b) (w : Occurrences (FlagLift F) f)
    (source : RealizesAt f w old)
    (value : ∀ x ∈ old.realDomain, old.realFunction x = (f.eval x : ℂ))
    (room : K.core.realDomain ⊆ old.realDomain)
    (listed : SelectedNativeMembers T₀ f old w)
    (native : ∀ j : PrimitiveLeaves f, NativeRecipeReplay (primitiveLeaf f old w j).occurrence) :
    ExtendsNative T₀ (NativeRealization K.core f) := by
  induction f generalizing old with
  | primitive model input word =>
    intro v T ⟨keep, same⟩ law
    obtain ⟨i, next, table, realized, covers⟩ := listed ()
    refine ⟨v, T, keep i, Extends.refl T, law, ?_⟩
    rw [same i]
    refine ⟨next, realized, realized.value, covers, fun _ => ?_⟩
    exact NativeRecipeReplay.of_table (native ()) table
  | coordinate j =>
    exact native_of_ordinary _ (inferInstanceAs (IsEmpty Empty))
      (extension_coordinate j) ⟨w, old, source, room, value⟩
  | monomial γ =>
    exact native_of_ordinary _ (inferInstanceAs (IsEmpty Empty))
      (extension_monomial scales γ) ⟨w, old, source, room, value⟩
  | analytic g G U real op base hol germ =>
    exact native_of_ordinary _ (inferInstanceAs (IsEmpty Empty))
      (extension_analytic (OrdinaryAnalytic.analyticLeaf _ K.core) g G U real op base hol germ)
      ⟨w, old, source, room, value⟩
  | polynomial p fs ih =>
    intro v T initial law
    have children (i) : ExtendsNative T₀ (NativeRealization K.core (fs i)) :=
      ih i (w.1 i) (w.2 i) (source.2 i).1 (source.2 i).2 (room.trans (source.1.1 i))
        (fun j => listed ⟨i, j⟩) (fun j => native ⟨i, j⟩)
    obtain ⟨v₁, T₁, slot, ext₁, law₁, selected⟩ :=
      native_family (fun i => NativeRealization K.core (fs i)) children T initial law
    have view := law₁
    obtain ⟨_, _, _, _, _, _, context, contextEq⟩ := view
    let args := jointOperands (joint T₁ law₁) slot
    let result := framePolyAtom args p
    have next := law₁.polynomial args p context contextEq slot (fun _ => rfl)
    refine ⟨v₁ + 1, _, Fin.last v₁, ext₁.trans (Extends.snoc T₁ result), next, ?_⟩
    rw [Fin.snoc_last]
    choose ws real values covers replays using selected
    have all := polynomial_joint args p
    refine ⟨⟨args.core, ws⟩, ⟨all, fun i => ⟨real i, values i⟩⟩, ?_, ?_, ?_⟩
    · intro x hx
      have prior := room (polyRealDomain_subset args hx)
      change (polyOrdinaryTerminalCore args p).realFunction x = _
      rw [all.2.2.1 x hx, ← value x prior, source.1.2.2.1 x prior]
      exact congrArg p.eval (funext fun i =>
        (values i x (all.1 i hx)).trans ((source.2 i).2 x (source.1.1 i prior)).symm)
    · intro x hx
      exact ⟨hx, mem_iInter.mpr fun i => covers i hx⟩
    · rintro ⟨i, address⟩
      exact replays i address

#print axioms extend_originalNativeRecipe

end Hilbert16.CleanRoom.Refinement
