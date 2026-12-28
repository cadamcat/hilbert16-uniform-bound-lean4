import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayPairs
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.FormalRules
import Hilbert16.CleanRoom.Calculus.RawAdmissible
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawRules
import Hilbert16.CleanRoom.Calculus.RawTerminal
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixBudget
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixCollision
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixPair
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixReads
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixRing
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixStep
import Hilbert16.CleanRoom.Calculus.SeriesTerminal
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # The finite earlier prefixes in a terminal identification

The terminal readings and their ordinary germs are computed over the
product ring. The shared earlier requirements include the fixed
Jacobian and its ordinary inverse, and otherwise only the projections
of the finitely selected raw terms.
Source: `04-calculus.tex:95–109,968–977,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.EliminationNumerics Hilbert16.ImplicitRoots
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u))
  (sign clean : Bool) (hA : clean = true → A.tree.array.IsPositive)

local notation "At" => sourceAtlas symbols A
local notation "last" => Fin.last m
local notation "Read" => Readings At sign last
local notation "raw" => openRules symbols A sign last
local notation "formal" => formalRules symbols sign
local notation "germ" => ComplexOrdinaryGerm (Fin.append b u)

include hA in
set_option maxHeartbeats 1500000 in
theorem series_represents_withPrefixes :
    ∃ (K : Space m → Finset (Source m q × Space (Fin.last m).val))
      (c : ∀ ν : Space m, OrdinaryCoefficient (n + q) (Fin.append b u)
        (((formal).run ν 0 m (A.tree.array sign)).coeff 0)),
      FiniteReadPrefixes last K ∧ ∀ ν, ↑(K ν) ⊆ oldLabels symbols A clean sign last ∧
        Represents (regularPoints symbols A sign last) (K ν)
          (seriesValue symbols A clean sign last ν) (((formal).run ν 0 m (A.tree.array sign)).coeff 0) (c ν) := by
  classical
  obtain ⟨K₀, old₀, base⟩ := regular_open symbols A sign last clean
  obtain ⟨v, inverse, J, coeff, oldJ, jac⟩ := leafInverse symbols A sign clean
  let allowed (i : PrefixBudget m) := oldLabels symbols A clean sign last ∩
    {x | x ∈ K₀ ∪ J ∨ i.Admits (ofPrefix last x.2)}
  have fixed (i : PrefixBudget m) : ↑(K₀ ∪ J) ⊆ allowed i :=
    fun x h => ⟨(Finset.coe_union K₀ J).trans_subset (union_subset old₀ oldJ) h, Or.inl h⟩
  have opened (i : PrefixBudget m) :
      ∃ L : Finset (Source m q × Space (Fin.last m).val), ↑L ⊆ allowed i ∧
        ∀ ρ, IsOpen (rawDomain L ρ ∩ regularPoints symbols A sign last ρ) :=
    ⟨K₀, fun x hx => fixed i (Finset.mem_union_left _ hx), base⟩
  let D := fun i => leafRing (allowed i) (regularPoints symbols A sign last) (opened i)
  let inv : Read := fun ρ x => (zeroJacobian symbols A sign last ρ x)⁻¹
  have leading (i) : (inv, v) ∈ D i :=
    ⟨J, coeff, fun _ h => fixed i (Finset.mem_union_right _ h), jac⟩
  have scalar (a : ℂ) (i) : ((raw).scalar a, (formal).scalar a) ∈ D i :=
    leaf_const a
  have deriv (r : Fin q) (i) (z : Read × germ) (hz : z ∈ D i) :
      ((raw).deriv r z.1, (formal).deriv r z.2) ∈ D i := by
    rw [formalRules_deriv]
    exact leaf_deriv (Fin.natAdd n r) hz
  have term (s : Source m q) (hs : Source.At m s)
      (support : ∀ ν, ((At s).tree.array sign).coeff ν ≠ 0 → ν ∈ sourceLabels clean s)
      (ν : FlagExponent m) (i : PrefixBudget m) (admit : i.Admits ν) :
      ((rawArray At sign last s (sourceLabels clean s)).coeff ν, ((At s).tree.array sign).coeff ν) ∈ D i := by
    refine leaf_raw_at s _ support ν fun hν => ⟨mem_oldLabels symbols A hs hν, Or.inr ?_⟩
    rw [ofPrefix_prefixOf, cut_last]
    exact admit
  let pair := (raw).paired formal
  let H := PrefixBudget.atDepth m
  have symbol (j : Fin m) (r : Fin q) : PrefixAt 0 H D (pair.symbol j r) := by
    refine ⟨fun p γ => {i | 0 < p → γ ∈ i p}, PrefixBudget.includes, fun ν _ i all => ?_⟩
    have read (im : Bool) := term (.symbol j r im) j.isLt (fun μ hμ => by
      obtain ⟨h1, h2⟩ := (symbols j (unknownDerivativeSlot n k r im)).support sign μ hμ
      refine ⟨coordinates_ext fun l => ?_, h2⟩
      rw [cut_coordinates, coordinates_zero]
      split_ifs with hl
      · exact h1 l hl
      · rfl) ν i all
    change (((raw).symbol j r).coeff ν, ((formal).symbol j r).coeff ν) ∈ D i
    rw [openRules_symbol symbols A sign last j.isLt, formalRules_symbol, coeff_const_mul, coeff_sub,
      coeff_const_mul, coeff_const_mul, coeff_sub, coeff_const_mul]
    exact pair_mul _ (scalar (1 / 2) i) (pair_sub _ (read false) (pair_mul _ (scalar Complex.I i) (read true)))
  have inputs : PrefixInputs pair (inv, v) 0 H D := by
    refine ⟨scalar, deriv, fun j _ => symbol j, fun j r => pairedCoefficients_support
      (openRules_first symbols A sign last j r) (formalRules_first symbols sign j r), fun r => ?_,
      ⟨fun _ => univ, fun _ => univ_mem, fun i _ => leading i⟩⟩
    exact ⟨fun p γ => {i | 0 < p → γ ∈ i p}, PrefixBudget.includes,
      fun ν _ i all => term (.equation r) trivial (formalRules_positive symbols sign r) ν i all⟩
  let X := rawArray At sign last .main (mainLabels m clean)
  let Y := A.tree.array sign
  have support : ∀ μ, Y.coeff μ ≠ 0 → μ ∈ sourceLabels clean (.main : Source m q) := by
    intro μ nz
    cases clean with
    | false => trivial
    | true =>
      change 0 ≤ μ
      exact le_of_not_gt fun h => nz (hA rfl sign μ h)
  have scalarArray : pairedCoefficients X Y ∈ prefixRing m H D :=
    ⟨fun p γ => {i | 0 < p → γ ∈ i p}, PrefixBudget.includes, term .main trivial support⟩
  obtain ⟨items, paid⟩ := PrefixBudget.run inputs scalarArray m le_rfl
  have full (ν : Space m) :
      (seriesValue symbols A clean sign last ν, ((formal).run ν 0 m Y).coeff 0) ∈
        D (fun r => items r (cut r (ofPrefix last ν))) := by
    have pay := paid (ofPrefix last ν)
    have label : exponentCoordinates m (ofPrefix last ν) = ν := by
      funext l
      rw [ofPrefix_coordinates, dite_eq_left (show l.val < (Fin.last m).val from l.isLt)]
      rfl
    have both := (raw).paired_run formal rfl (openRules_first symbols A sign last)
      (formalRules_first symbols sign) (openRules_positive symbols A sign last) (formalRules_positive symbols sign)
      inv v X Y ν m 0
    rw [formalRules_solve symbols sign inverse] at both
    dsimp only [pair] at pay
    rw [label, both] at pay
    unfold seriesValue seriesArray
    rw [label]
    exact pay
  change ∀ ν : Space m, ∃ (K : Finset (Source m q × Space (Fin.last m).val))
    (c : OrdinaryCoefficient (n + q) (Fin.append b u) (((formal).run ν 0 m Y).coeff 0)),
    ↑K ⊆ allowed (fun r => items r (cut r (ofPrefix last ν))) ∧
    Represents (regularPoints symbols A sign last) K (seriesValue symbols A clean sign last ν)
      (((formal).run ν 0 m Y).coeff 0) c at full
  choose K c sub serves using full
  refine ⟨K, c, ?_, fun ν => ⟨(sub ν).trans inter_subset_left, serves ν⟩⟩
  intro r positive γ
  refine ⟨((K₀ ∪ J).image fun x => cut r (ofPrefix last x.2)) ∪ items r γ, ?_⟩
  intro α eq x hx
  rcases (sub α hx).2 with already | extra
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ already)
  · subst γ
    exact Finset.mem_union_right _ (extra r positive)

#print axioms series_represents_withPrefixes

end Hilbert16.CleanRoom.Series
