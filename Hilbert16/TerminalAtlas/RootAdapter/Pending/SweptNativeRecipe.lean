import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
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
import Hilbert16.CleanRoom.Calculus.CanonicalLeaves
import Hilbert16.CleanRoom.Calculus.CanonicalList
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticCore
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticLeaf
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticRule
import Hilbert16.CleanRoom.Calculus.SweptRecipeRules
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.CleanRoom.Tools.PassivePrimitiveRebuild
import Hilbert16.CleanRoom.WeightedCurves.SweptListedLaw
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FramePolynomial.Atom
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ListedNativeRecipe
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipeReplays
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveCohortSelection
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RecipePrimitiveLeaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptReplayBounds
/-! # The original native recipe over its selected swept answers -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.FramePolynomial Hilbert16.PacketCalculus Joint JointGrowth CanonicalList

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {K : RealPacketField (FlagLift F) F n b}

/-- A recipe extends the list over its fixed primitive library and
retains a swept law on the extended list. -/
def ExtendsSweptRecipe {v₀ : ℕ} (T₀ : Fin v₀ → FrameAtom K.core)
    (property : PacketCore (FlagLift F) F n b → Prop) : Prop :=
  ∀ {v : ℕ} (T : Fin v → FrameAtom K.core), Extends T₀ T → SweptListedLaw K.core T →
    ∃ (v' : ℕ) (T' : Fin v' → FrameAtom K.core) (out : Fin v'),
      Extends T T' ∧ SweptListedLaw K.core T' ∧ property (T' out).core

/-- The operations on the very list containing the primitive occurrences.
The context and the operands of each polynomial are selected before
appending the new scalar. Source: `04-calculus.tex:95–127,185–354`. -/
structure NativeRecipeListRules (K : RealPacketField (FlagLift F) F n b)
    (Law : ∀ {v : ℕ}, (Fin v → FrameAtom K.core) → Prop) : Prop where
  listed : ∀ {v : ℕ} {Y : Fin v → FrameAtom K.core}, Law Y → ListedLaw K.core Y
  coordinate : ∀ {v : ℕ} {Y : Fin v → FrameAtom K.core}, Law Y →
    ∀ c, (Y c).core = K.core → ∀ j, Law (Fin.snoc Y (coordinateAtom K j))
  monomial : ∀ {v : ℕ} {Y : Fin v → FrameAtom K.core}, Law Y →
    ∀ c γ, Law (Fin.snoc Y (monomialAtom (Y c) γ))
  ordinaryAnalytic : ∀ {v : ℕ} {Y : Fin v → FrameAtom K.core}, Law Y →
    ∀ c, (Y c).core = K.core → ∀ (L : OrdinaryAnalytic.Datum n b)
      (inside : ∀ x ∈ K.core.realDomain, (fun i => (x (Fin.castAdd k i) : ℂ)) ∈ L.domain),
      Law (Fin.snoc Y (L.atom K.core inside))
  polynomial : ∀ {v s : ℕ} {Y : Fin v → FrameAtom K.core}, Law Y →
    ∀ (X : PacketTuple K.core s) (p : PacketPolynomial s) (c : Fin v), (Y c).core = K.core →
      ∀ input : Fin s → Fin v, (∀ i, (Y (input i)).core = X.core i) → Law (Fin.snoc Y (framePolyAtom X p))

/-- The extended list keeps the selected law over the same base chart. -/
def ExtendsRecipeWith (Law : ∀ {v : ℕ}, (Fin v → FrameAtom K.core) → Prop)
    {v₀ : ℕ} (T₀ : Fin v₀ → FrameAtom K.core) (property : PacketCore (FlagLift F) F n b → Prop) : Prop :=
  ∀ {v : ℕ} (T : Fin v → FrameAtom K.core), Extends T₀ T → Law T →
    ∃ (v' : ℕ) (T' : Fin v' → FrameAtom K.core) (out : Fin v'),
      Extends T T' ∧ Law T' ∧ property (T' out).core

variable {Law : ∀ {v : ℕ}, (Fin v → FrameAtom K.core) → Prop}

private theorem extendRecipeWith_family {v₀ v s : ℕ} {T₀ : Fin v₀ → FrameAtom K.core}
    (member : Fin s → PacketCore (FlagLift F) F n b → Prop)
    (append : ∀ i, ExtendsRecipeWith (K := K) (@Law) T₀ (member i)) (T : Fin v → FrameAtom K.core)
    (initial : Extends T₀ T) (law : Law T) :
    ∃ (v' : ℕ) (T' : Fin v' → FrameAtom K.core) (slot : Fin s → Fin v'),
      Extends T T' ∧ Law T' ∧ ∀ i, member i (T' (slot i)).core := by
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

/-- Replay the original expression on the selected members of a swept
list. Each appended atom retains its original realization and every
primitive retains its native table on the projected inputs.
Source: `04-calculus.tex:95–127,185–354,1107–1137`. -/
theorem extend_nativeRecipeWith (rules : NativeRecipeListRules K (@Law)) {v₀ : ℕ} (T₀ : Fin v₀ → FrameAtom K.core)
    (joint : JointOfListed K.core)
    (scales : ∀ x ∈ K.core.realDomain, K.scale x = C.scale x)
    (f : RootExpression C) (old : PacketCore (FlagLift F) F n b) (w : Occurrences (FlagLift F) f)
    (source : RealizesAt f w old)
    (value : ∀ x ∈ old.realDomain, old.realFunction x = (f.eval x : ℂ))
    (room : K.core.realDomain ⊆ old.realDomain)
    (listed : SelectedNativeMembers T₀ f old w)
    (native : ∀ j : PrimitiveLeaves f, NativeRecipeReplay (primitiveLeaf f old w j).occurrence) :
    ExtendsRecipeWith (K := K) (@Law) T₀ (NativeRealization K.core f) := by
  induction f generalizing old with
  | primitive model input word =>
    intro v T ⟨keep, same⟩ law
    obtain ⟨i, next, table, realized, covers⟩ := listed ()
    refine ⟨v, T, keep i, Extends.refl T, law, ?_⟩
    rw [same i]
    refine ⟨next, realized, realized.value, covers, fun _ => ?_⟩
    exact NativeRecipeReplay.of_table (native ()) table
  | coordinate j =>
    intro v T _ law
    obtain ⟨_, _, _, _, _, _, c, context⟩ := rules.listed law
    let Z := coordinateAtom K j
    refine ⟨v + 1, _, Fin.last v, Extends.snoc T Z, rules.coordinate law c context j, ?_⟩
    rw [Fin.snoc_last (α := fun _ => FrameAtom K.core)]
    exact ⟨ULift.up (), coordinateCore_built C K j, fun _ _ => rfl, subset_rfl, fun j => j.elim⟩
  | monomial γ =>
    intro v T _ law
    obtain ⟨_, _, _, _, _, _, c, context⟩ := rules.listed law
    let Z := monomialAtom (T c) γ
    refine ⟨v + 1, _, Fin.last v, Extends.snoc T Z, rules.monomial law c γ, ?_⟩
    rw [Fin.snoc_last (α := fun _ => FrameAtom K.core)]
    have core : Z.core = Calculation.currentCore K.core γ :=
      congrArg (fun L => Calculation.currentCore L γ) context
    refine ⟨ULift.up (), monomialAtom_built C (T c) γ, ?_, ?_, fun j => j.elim⟩
    · rw [core]
      intro x hx
      have inFrame : x ∈ K.core.realDomain := (Calculation.current_core_spec K.core γ).2.real_subset hx
      rw [Calculation.current_core_value K γ x hx, scales x inFrame]
      rfl
    · rw [core]
      exact subset_rfl
  | analytic g G U real op base hol germ =>
    intro v T _ law
    obtain ⟨_, _, _, _, _, _, c, context⟩ := rules.listed law
    let L := OrdinaryAnalytic.ofLeaf g G U real op base hol germ
    have certificate : Certified (FlagLift F) K.core (.analytic g G U real op base hol germ : RootExpression C) :=
      ⟨w, old, source, room, value⟩
    have inside := OrdinaryAnalytic.ofLeaf_inside (FlagLift F) K.core certificate
    let Z := L.atom K.core inside
    refine ⟨v + 1, _, Fin.last v, Extends.snoc T Z, rules.ordinaryAnalytic law c context L inside, ?_⟩
    rw [Fin.snoc_last (α := fun _ => FrameAtom K.core)]
    refine ⟨ULift.up (), ⟨⟨fun _ _ _ => rfl, ?_, ?_⟩, fun _ _ hx => hx.2⟩,
      ?_, subset_rfl, fun j => j.elim⟩
    · intro sign
      change (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b) L.ordinaryGerm).coeff
        (0 : Retest.FlagExponent m) = _
      rw [Retest.CoefficientArray.coeff_constantHom, ite_eq_left rfl]
      rfl
    · intro sign ν ne
      change (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b) L.ordinaryGerm).coeff ν = 0
      rw [Retest.CoefficientArray.coeff_constantHom, ite_eq_right ne]
    · intro x hx
      have oldRoom := room hx
      rw [← value x oldRoom, ← old.realFunction_identity x oldRoom]
      exact (source.1.1 (old.realCentral x oldRoom).representative _
        (old.realCentral x oldRoom).contains).symm
  | polynomial p fs ih =>
    intro v T initial law
    have children (i) : ExtendsRecipeWith (K := K) (@Law) T₀ (NativeRealization K.core (fs i)) :=
      ih i (w.1 i) (w.2 i) (source.2 i).1 (source.2 i).2 (room.trans (source.1.1 i))
        (fun j => listed ⟨i, j⟩) (fun j => native ⟨i, j⟩)
    obtain ⟨v₁, T₁, slot, ext₁, law₁, selected⟩ :=
      extendRecipeWith_family (fun i => NativeRealization K.core (fs i)) children T initial law
    have view := rules.listed law₁
    obtain ⟨_, _, _, _, _, _, context, contextEq⟩ := view
    let args := jointOperands (joint T₁ (rules.listed law₁)) slot
    let result := framePolyAtom args p
    have next := rules.polynomial law₁ args p context contextEq slot (fun _ => rfl)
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

/-- Replay the original expression on the selected members of a swept
list. Each appended atom retains its original realization and every
primitive retains its native table on the projected inputs.
Source: `04-calculus.tex:95–127,185–354,1107–1137`. -/
theorem extend_sweptNativeRecipe {v₀ : ℕ} (T₀ : Fin v₀ → FrameAtom K.core)
    (joint : JointOfListed K.core)
    (scales : ∀ x ∈ K.core.realDomain, K.scale x = C.scale x)
    (f : RootExpression C) (old : PacketCore (FlagLift F) F n b) (w : Occurrences (FlagLift F) f)
    (source : RealizesAt f w old)
    (value : ∀ x ∈ old.realDomain, old.realFunction x = (f.eval x : ℂ))
    (room : K.core.realDomain ⊆ old.realDomain)
    (listed : SelectedNativeMembers T₀ f old w)
    (native : ∀ j : PrimitiveLeaves f, NativeRecipeReplay (primitiveLeaf f old w j).occurrence) :
    ExtendsSweptRecipe T₀ (NativeRealization K.core f) := by
  have rules : NativeRecipeListRules K (fun Y => SweptListedLaw K.core Y) :=
    ⟨fun h => h.listed, fun h => h.coordinate K, fun h => h.monomial,
      fun h => h.ordinaryAnalytic, fun h => h.polynomial⟩
  intro v T ext law
  exact extend_nativeRecipeWith rules T₀ joint scales f old w source value room listed native T ext law

#print axioms extend_nativeRecipeWith
#print axioms extend_sweptNativeRecipe

end Hilbert16.CleanRoom.Refinement
