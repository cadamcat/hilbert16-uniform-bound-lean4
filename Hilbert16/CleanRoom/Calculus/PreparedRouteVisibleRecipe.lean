import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteLeadingFromFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteStore
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.PrefixSupport
/-! # The recorded recipe of a visible regular chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {later : LaterWordsFamily}

/-- Monomial occurrences of the stored expression, including inside
differentiations and analytic operations. Source: `05-elimination.tex:264–281`. -/
def recipeMonomials {d n m k : ℕ} : PacketFormula d n m k → List (Space m)
  | .monomial γ => [γ]
  | .add f g | .mul f g => recipeMonomials f ++ recipeMonomials g
  | .deriv _ f | .freeDeriv _ f => recipeMonomials f
  | .analytic s _ _ fs => (List.ofFn fun i : Fin s => recipeMonomials (fs i)).flatten
  | _ => []

/-- The slot supplying a width in the displayed equation. The first
form replaces a transverse scalar by its signed width. The second
multiplies an independent ordinary parameter by the width.
Source: `05-elimination.tex:103–117,354–372,741–772,878–900`. -/
def recipeWidthSlots {d n m k : ℕ} : PacketFormula d n m k → List (Fin d)
  | .add (.base _) (.mul (.const _) (.base w)) => [w]
  | .add (.ordinary _) (.mul (.const _) (.mul (.base w) (.ordinary _))) => [w]
  | _ => []

private def solvesStoredSlot (slot : ℕ) : Instruction → Prop
  | .solve _ _ idx => ∃ j, (idx j).val = slot
  | _ => False

/-- The added literal steps of the recipe. A saturated retest replaces
the initial history by its chronological copy before adding steps.
The physical map at the splice is read at the input of the first added
step, on the domain of the final chart. Source: `05-elimination.tex:48–58,254–269,627–635`;
`04-calculus.tex:1107–1137`. -/
structure PreparedVisibleRecipe (X E : PreparedEndpoint later source)
    (map : RealPacketMap (X.slots 0) (E.slots 0)) where
  start : PreparedEndpoint later source
  old_prefix : E.instructions.take start.path.length = start.instructions
  entry : PreparedPosition later source (E.n + E.k)
  entry_at : E.path[start.path.length]? = some entry
  before : entry.before = start
  reads : (∃ h : entry.before = X, ∀ x ∈ (E.slots 0).core.realDomain,
    map.map x = cast (congrArg (fun U : PreparedEndpoint later source => Space (U.n + U.k)) h)
      (entry.input x)) ∨
    ∃ (retained : PreparedRetention X entry.before) (s : ℕ → ℕ),
      retained.Chronological s ∧ ∀ x ∈ (E.slots 0).core.realDomain,
        map.map x = retained.project (entry.input x)

namespace PreparedVisibleRecipe

variable {X E : PreparedEndpoint later source} {map : RealPacketMap (X.slots 0) (E.slots 0)}

def steps (R : PreparedVisibleRecipe X E map) :=
  E.path.drop R.start.path.length

/-- Power bounds for the denominators at their actual prefix inputs.
Signed width and thickness equations read the same stored width that
the following regular solve uses. Source: `05-elimination.tex:69–82,627–635`. -/
def Moderate (R : PreparedVisibleRecipe X E map) (ρ : ℕ → ℝ) : Prop :=
  (∀ p ∈ R.steps, ∀ f : PacketFormula (p.before.d + 1) p.before.n p.before.m p.before.k,
    p.instruction = .absorb f → ∀ v : FlagExponent p.before.m,
      0 < v → -exponentCoordinates p.before.m v ∈ recipeMonomials f →
      ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ᶠ a in atTop, c * ρ a ^ N ≤
        (p.before.slots 0).monomial v (p.input (E.anchors.point a))) ∧
  (∀ t (p : PreparedPosition later source (E.n + E.k)),
    R.steps[t]? = some p →
    ∀ f : PacketFormula (p.before.d + 1) p.before.n p.before.m p.before.k,
      p.instruction = .absorb f →
      (∃ q, R.steps[t + 1]? = some q ∧ solvesStoredSlot (p.before.d + 1) q.instruction) →
      ∀ w ∈ recipeWidthSlots f, ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ᶠ a in atTop, c * ρ a ^ N ≤
        |(p.before.slots w).value (p.input (E.anchors.point a))|)

/-- Power moderation transfers through a lower power comparison on the
same hits, for both stored divisors and the actual equation widths.
Source: `05-elimination.tex:69–82,797–806,827–834`. -/
theorem Moderate.of_power_bound {R : PreparedVisibleRecipe X E map} {σ ρ : ℕ → ℝ}
    (old : R.Moderate σ) (nonnegative : ∀ᶠ a in atTop, 0 ≤ ρ a)
    {c : ℝ} (positive : 0 < c) (K : ℕ) (compares : ∀ᶠ a in atTop, c * ρ a ^ K ≤ σ a) :
    R.Moderate ρ := by
  have pay (value : ℕ → ℝ)
      (bound : ∃ (B : ℝ) (N : ℕ), 0 < B ∧ ∀ᶠ a in atTop, B * σ a ^ N ≤ value a) :
      ∃ (B : ℝ) (N : ℕ), 0 < B ∧ ∀ᶠ a in atTop, B * ρ a ^ N ≤ value a := by
    obtain ⟨B, N, hB, paid⟩ := bound
    refine ⟨B * c ^ N, K * N, mul_pos hB (pow_pos positive _), ?_⟩
    filter_upwards [nonnegative, compares, paid] with a ha hc hp
    calc
      B * c ^ N * ρ a ^ (K * N) = B * (c * ρ a ^ K) ^ N := by
        rw [pow_mul, mul_pow, mul_assoc]
      _ ≤ B * σ a ^ N := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg positive.le (pow_nonneg ha _)) hc _) hB.le
      _ ≤ value a := hp
  exact ⟨fun p hp f hf ν hν occurrence => pay _ (old.1 p hp f hf ν hν occurrence),
    fun t p hp f hf solve w hw => pay _ (old.2 t p hp f hf solve w hw)⟩

variable (X) (f : PacketFormula (X.d + 1) X.n X.m X.k)
  (valid : Stage.wellFormed X.slots X.anchors f)
  (read : (PreparedState.initial (A := X.anchors) X.chain.ready.1).Reading (f.value X.slots))
  (positive : (read.next.fields read.slot).Positive)

/-- A sole storage recut starts at the given chart and records the
stored formula as the first and only added instruction. Source:
`05-elimination.tex:264–281,687–708`. -/
def ofAbsorb : PreparedVisibleRecipe X
    (X.chain.absorb X.chain.ready.1 f valid read positive).endpoint read.storedMap.toRealPacketMap where
  start := X
  entry := ⟨X, .absorb f, read.storedMap.map, read.storedMap.subsequence, read.storedMap.strictMono⟩
  old_prefix := by
    change ((PreparedPosition.append X X.path (.absorb f) read.storedMap.map
      read.storedMap.subsequence read.storedMap.strictMono).map PreparedPosition.instruction).take
      X.path.length = X.path.map PreparedPosition.instruction
    simp [PreparedPosition.append, List.map_map, Function.comp_def]
  entry_at := by
    change (PreparedPosition.append X X.path (.absorb f) read.storedMap.map
      read.storedMap.subsequence read.storedMap.strictMono)[X.path.length]? = _
    rw [PreparedPosition.append, List.getElem?_append_right (by simp)]
    simp <;> rfl
  before := rfl
  reads := Or.inl ⟨rfl, fun _ _ => rfl⟩

theorem steps_ofAbsorb :
    (ofAbsorb X f valid read positive).steps =
      [⟨X, .absorb f, read.storedMap.map, read.storedMap.subsequence, read.storedMap.strictMono⟩] := by
  change (PreparedPosition.append X X.path (.absorb f) read.storedMap.map
    read.storedMap.subsequence read.storedMap.strictMono).drop X.path.length = _
  simp [PreparedPosition.append] <;> rfl

/-- A leading division uses its leading monomial as the only divisor.
Its exact storage recut introduces no width equation. Source:
`05-elimination.tex:69–75,691–707`. -/
theorem moderate_leadingAbsorb (i : Fin (X.d + 1)) (ν : FlagExponent X.m)
    {valid : Stage.wellFormed X.slots X.anchors (.mul (.base i) (.monomial (-exponentCoordinates X.m ν)))}
    {read : (PreparedState.initial (A := X.anchors) X.chain.ready.1).Reading
      (value X.slots (.mul (.base i) (.monomial (-exponentCoordinates X.m ν))))}
    (positive : (read.next.fields read.slot).Positive) (ρ : ℕ → ℝ)
    (bound : ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ᶠ a in atTop, c * ρ a ^ N ≤
      (X.slots 0).monomial ν (X.anchors.point (read.storedMap.subsequence a))) :
    (ofAbsorb X _ valid read positive).Moderate ρ := by
  let R := ofAbsorb X (.mul (.base i) (.monomial (-exponentCoordinates X.m ν))) valid read positive
  change R.Moderate ρ
  have stepsEq := steps_ofAbsorb X (.mul (.base i) (.monomial (-exponentCoordinates X.m ν))) valid read positive
  change R.steps = _ at stepsEq
  constructor
  · intro p hp g hg v _ hv
    rw [stepsEq] at hp
    obtain rfl := List.mem_singleton.mp hp
    change (Instruction.absorb (.mul (.base i) (.monomial (-exponentCoordinates X.m ν)))) =
      Instruction.absorb g at hg
    have same : g = .mul (.base i) (.monomial (-exponentCoordinates X.m ν)) := by
      injection hg with _ _ _ _ eq
      exact eq.symm
    subst g
    have eq : -exponentCoordinates X.m v = -exponentCoordinates X.m ν := by
      simpa [recipeMonomials] using hv
    have exponentEq : v = ν := by
      simpa only [exponentOfCoordinates_coordinates] using congrArg (exponentOfCoordinates X.m) (neg_injective eq)
    subst v
    obtain ⟨c, N, hc, h⟩ := bound
    refine ⟨c, N, hc, h.mono fun a ha => ?_⟩
    change c * ρ a ^ N ≤ (X.slots 0).monomial ν (read.storedMap.map (read.storedMap.anchors.point a))
    rw [read.storedMap.exact_hit]
    exact ha
  · intro t p hit g hg solve
    obtain ⟨q, hq, _⟩ := solve
    rw [stepsEq] at hq
    simp at hq

end PreparedVisibleRecipe

#print axioms PreparedVisibleRecipe.Moderate.of_power_bound
#print axioms PreparedVisibleRecipe.moderate_leadingAbsorb

end Hilbert16.CleanRoom.Route
