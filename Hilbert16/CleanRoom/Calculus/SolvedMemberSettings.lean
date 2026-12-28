import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedMemberNodes
import Hilbert16.Retest.PrefixSupport
/-! # The constants of a solved member exist

Every solved member has its constants for any positive constant of the rates. Its old core is an atom of the frame of the context, so
it has the logarithms and the background atlases of the context. The children of an equation at the zero prefix are read among the
nonnegative exponents, so below a budget they are finitely many and nonnegative: at each node an exponent at most one lies below the
positive ones. The closure values of the owning seeds are positive and finitely many below one, so a gain lies below them and below
the exponents of the nodes.
Source: `04-calculus.tex:291–306,407–429,494–537,1060–1084`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)

/-- A finite set of positive numbers has a positive lower bound. -/
theorem exists_pos_le_finset (s : Finset ℝ) (pos : ∀ a ∈ s, 0 < a) : ∃ c : ℝ, 0 < c ∧ ∀ a ∈ s, c ≤ a := by
  by_cases h : s.Nonempty
  · exact ⟨s.min' h, pos _ (s.min'_mem h), fun a ha => s.min'_le a ha⟩
  · exact ⟨1, one_pos, fun a ha => (h ⟨a, ha⟩).elim⟩

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {old : Fin v → FrameAtom Ko}
  {C' : PacketCore G.Lift F n b}

/-- The children of an equation at the zero prefix are nonnegative. -/
theorem kids_equation_nonneg (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u))
    (clean sign : Bool) (j : Fin m) (r : Fin q) (Bd : ℝ) :
    ∀ a ∈ kids symbols A clean sign j (.equation r) 0 Bd, 0 ≤ a := by
  intro a ha
  have h := (Set.Finite.mem_toFinset _).mp ha
  have hn : (0 : FlagExponent m) + unit j a ∈ nonnegExponents m := h.2.2.2
  rw [zero_add] at hn
  exact unit_nonneg hn

/-- Every solved member has its constants, at any positive constant of the rates. -/
theorem exists_memberSetting (frameCut : PacketRestriction S.context Ko) (X : SolvedMembers G old C')
    (e : Fin v) {c₀ : ℝ} (c0 : 0 < c₀) :
    ∃ M : MemberSetting X e, M.c₀ = c₀ := by
  classical
  -- at each node an exponent at most one below the positive children of the equations at the zero prefix
  have nodeBound (i : MemberNode m) : ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ r, ∀ a ∈ kids (contextSymbols S)
      (SheetService.memberAtlas (old e).core i.1) (SheetService.memberClean (X.clean e) i.1) i.2.1 i.2.2 (.equation r) 0
      (max 0 1 + 1), a = 0 ∨ p ≤ a := by
    let K : Finset ℝ := (Finset.univ : Finset (Fin q)).biUnion fun r => (kids (contextSymbols S)
      (SheetService.memberAtlas (old e).core i.1) (SheetService.memberClean (X.clean e) i.1) i.2.1 i.2.2 (.equation r) 0
      (max 0 1 + 1)).filter (0 < ·)
    obtain ⟨c, c0', hc⟩ := exists_pos_le_finset K fun a ha => by
      obtain ⟨r, -, ha⟩ := Finset.mem_biUnion.mp ha
      exact (Finset.mem_filter.mp ha).2
    refine ⟨min c 1, lt_min c0' one_pos, min_le_right _ _, fun r a ha => ?_⟩
    rcases (kids_equation_nonneg _ _ _ _ _ r _ a ha).eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr ((min_le_left _ _).trans
        (hc a (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_filter.mpr ⟨ha, h⟩⟩)))
  choose p p0 p1 hp using nodeBound
  -- a positive number at most one below the closure values of the owning seeds
  obtain ⟨g₀, g0, g1, hg⟩ : ∃ g₀ : ℝ, 0 < g₀ ∧ g₀ ≤ 1 ∧
      ∀ sign (j : Fin m), ∀ g ∈ closureValues (fullOwningSeeds P sign j), g₀ ≤ g := by
    have fin : (⋃ (sign : Bool) (j : Fin m), closureValues (fullOwningSeeds P sign j) ∩ Iic 1).Finite :=
      Set.finite_iUnion fun sign => Set.finite_iUnion fun j => closureValues_finite _ 1
    obtain ⟨c, c0', hc⟩ := exists_pos_le_finset fin.toFinset fun a ha => by
      obtain ⟨sign, ha⟩ := Set.mem_iUnion.mp (fin.mem_toFinset.mp ha)
      obtain ⟨j, ha⟩ := Set.mem_iUnion.mp ha
      exact closureValues_pos _ ha.1
    refine ⟨min c 1, lt_min c0' one_pos, min_le_right _ _, fun sign j g hg => ?_⟩
    by_cases h1 : g ≤ 1
    · exact (min_le_left _ _).trans
        (hc g (fin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨sign, Set.mem_iUnion.mpr ⟨j, hg, h1⟩⟩)))
    · exact (min_le_right _ _).trans (not_le.mp h1).le
  -- the least exponent of the nodes
  obtain ⟨pm, pm0, hpm⟩ := exists_pos_le_finset ((Finset.univ : Finset (MemberNode m)).image p) fun a ha => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    exact p0 i
  have hpm' (i : MemberNode m) : pm ≤ p i := hpm _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have low0 : 0 < min g₀ pm := lt_min g0 pm0
  let M : MemberSetting X e :=
    { gain := min g₀ pm / 2
      c₀ := c₀
      gain0 := half_pos low0
      c0 := c0
      low := fun sign j g mem => (half_le_self low0.le).trans ((min_le_left _ _).trans (hg sign j g mem))
      logs := (old e).logarithm_frame.trans frameCut.logarithm
      backAtlas := fun l => congrFun ((old e).backgroundAtlas_frame.trans frameCut.backgroundAtlas) l
      p := p
      lt := fun i => (half_lt_self low0).trans_le ((min_le_right _ _).trans (hpm' i))
      p1 := p1
      least := hp }
  exact ⟨M, rfl⟩

#print axioms exists_memberSetting

end Hilbert16.CleanRoom.Series
