import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayPairs
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.FilledAtlas
import Hilbert16.CleanRoom.Calculus.LabelPull
import Hilbert16.CleanRoom.Calculus.RawAdmissible
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawRules
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.Calculus.SolvedMemberReads
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The leaf labels of a solved scalar at every mark

At the last depth the raw functions of the sources are their ordinary coefficients, read at every mark. A reading of
them at one mark is therefore one at every other mark, with the same raw domains and the same raw values. The
re-expanded raw functions, the Jacobian at the zero prefix and its regular points are made from these values by the
coefficient rules, which act on each reading alone: the functions of a reading which take one value at two readings
form a subring which the rules keep. So the leaf labels of a solved scalar have a copy of each representative at every
mark, with the same domain and value.
Source: `04-calculus.tex:90–109,356–402,968–977,1018–1049,1068–1076,1086–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent)

section Retag

variable {Tag : Type} {m k N : ℕ} {F : FlagSignature m k} {b : Space N} {σ : Type} {At : σ → PacketAtlas Tag F N b}
  {sign : Bool} {p : Fin (m + 1)}

/-- A reading moved to another mark by copies of its representatives. -/
def Reading.retag (copies : ∀ s (α : Space p.val), ScalarCopiesAtMarks ((At s).raw sign ⟨p, α⟩))
    (ρ : Reading At sign p) (t : Tag) : Reading At sign p where
  tag := t
  rep s α := (fun r => (copies s α r t).choose) '' ρ.rep s α
  same s α := by
    rintro _ ⟨r, _, rfl⟩
    exact (copies s α r t).choose_spec.1

variable (copies : ∀ s (α : Space p.val), ScalarCopiesAtMarks ((At s).raw sign ⟨p, α⟩))

/-- A moved reading has the same raw domains. -/
theorem Reading.retag_domain (ρ : Reading At sign p) (t : Tag) (s : σ) (α : Space p.val) :
    Reading.domain s α (ρ.retag copies t) = Reading.domain s α ρ := by
  ext x
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, hx⟩
    refine ⟨r, hr, ?_⟩
    rwa [(copies s α r t).choose_spec.2.1] at hx
  · rintro ⟨r, hr, hx⟩
    refine ⟨_, ⟨r, hr, rfl⟩, ?_⟩
    rwa [(copies s α r t).choose_spec.2.1]

/-- A moved reading has the same raw values. -/
theorem Reading.retag_value (ρ : Reading At sign p) (t : Tag) (s : σ) (α : Space p.val) :
    Reading.value s α (ρ.retag copies t) = Reading.value s α ρ := by
  funext x
  by_cases hx : x ∈ Reading.domain s α ρ
  · obtain ⟨r, hr, hxr⟩ := hx
    have moved : (copies s α r t).choose ∈ (ρ.retag copies t).rep s α := ⟨r, hr, rfl⟩
    have here : x ∈ ((At s).raw sign ⟨p, α⟩).domain (copies s α r t).choose := by
      rw [(copies s α r t).choose_spec.2.1]
      exact hxr
    rw [Reading.value_eq moved here, Reading.value_eq hr hxr, (copies s α r t).choose_spec.2.2]
  · have hx' : x ∉ Reading.domain s α (ρ.retag copies t) := by
      rwa [Reading.retag_domain]
    simp only [Reading.value, dite_eq_right hx, dite_eq_right hx']

/-- A moved reading of single representatives has single representatives. -/
theorem Reading.retag_single {ρ : Reading At sign p} (single : ρ.Single) (t : Tag) : (ρ.retag copies t).Single :=
  fun s α => (single s α).image _

/-- The pairs of functions of a reading whose values at two readings agree. -/
def readingPair (ρ ρ' : Reading At sign p) : Subring (Readings At sign p × Readings At sign p) :=
  RingHom.eqLocus ((Pi.evalRingHom (fun _ : Reading At sign p => ComplexSpace (N + k) → ℂ) ρ).comp
      (RingHom.fst _ _))
    ((Pi.evalRingHom (fun _ : Reading At sign p => ComplexSpace (N + k) → ℂ) ρ').comp (RingHom.snd _ _))

theorem mem_readingPair {ρ ρ' : Reading At sign p} {f f' : Readings At sign p} :
    (f, f') ∈ readingPair ρ ρ' ↔ f ρ = f' ρ' := Iff.rfl

/-- The arrays of raw functions of two readings with the same raw values are related. -/
theorem rawArray_pair {ρ ρ' : Reading At sign p} (values : ∀ s α, Reading.value s α ρ = Reading.value s α ρ')
    (s : σ) (L : Set (FlagExponent m)) :
    (rawArray At sign p s L, rawArray At sign p s L) ∈ pairArrays m (readingPair ρ ρ') := fun ν => by
  change ((rawArray At sign p s L).coeff ν, (rawArray At sign p s L).coeff ν) ∈ readingPair ρ ρ'
  by_cases hν : ν ∈ reachable (At s).tree sign p.val ∩ L
  · rw [rawArray_of_mem hν]
    exact values s _
  · rw [rawArray_of_notMem hν]
    exact (readingPair ρ ρ').zero_mem

end Retag

section Rules

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (sign : Bool)
  (p : Fin (m + 1))

/-- The rules over the raw functions keep the functions which take one value at two readings with the same raw
values, and the Jacobian at the zero prefix is one of them. Source: `04-calculus.tex:356–402,968–977,1018–1049`. -/
theorem rawRules_kept {ρ ρ' : Reading (sourceAtlas symbols A) sign p}
    (values : ∀ s α, Reading.value s α ρ = Reading.value s α ρ') :
    zeroJacobian symbols A sign p ρ = zeroJacobian symbols A sign p ρ' ∧
      Kept (rawRules symbols A sign p) (rawRules symbols A sign p) m (pairArrays m (readingPair ρ ρ')) := by
  have scalar (c : ℂ) : ((openRules symbols A sign p).scalar c, (openRules symbols A sign p).scalar c) ∈
      readingPair ρ ρ' := rfl
  have deriv (i : Fin q) (x x' : Readings (sourceAtlas symbols A) sign p) (h : (x, x') ∈ readingPair ρ ρ') :
      ((openRules symbols A sign p).deriv i x, (openRules symbols A sign p).deriv i x') ∈ readingPair ρ ρ' := by
    have h' : x ρ = x' ρ' := h
    change wirt (unknownCoordinate n k i) (x ρ) = wirt (unknownCoordinate n k i) (x' ρ')
    rw [h']
  have const (c : ℂ) : (CoefficientArray.constantHom m (Readings (sourceAtlas symbols A) sign p) (fun _ _ => c),
      CoefficientArray.constantHom m (Readings (sourceAtlas symbols A) sign p) (fun _ _ => c)) ∈
      pairArrays m (readingPair ρ ρ') :=
    pair_constant (show ((fun _ _ => c : Readings (sourceAtlas symbols A) sign p),
      (fun _ _ => c : Readings (sourceAtlas symbols A) sign p)) ∈ readingPair ρ ρ' from rfl)
  have symbol (j : Fin m) (i : Fin q) :
      ((openRules symbols A sign p).symbol j i, (openRules symbols A sign p).symbol j i) ∈
        pairArrays m (readingPair ρ ρ') := by
    by_cases hj : j.val < p.val
    · rw [openRules_symbol symbols A sign p hj]
      exact pair_mul _ (const _) (pair_sub _ (rawArray_pair values _ _) (pair_mul _ (const _) (rawArray_pair values _ _)))
    · rw [openRules_symbol_late symbols A sign p hj]
      exact (pairArrays m (readingPair ρ ρ')).zero_mem
  have equation (r : Fin q) :
      ((openRules symbols A sign p).equation r, (openRules symbols A sign p).equation r) ∈
        pairArrays m (readingPair ρ ρ') :=
    rawArray_pair values _ _
  have jacobian : (zeroJacobian symbols A sign p, zeroJacobian symbols A sign p) ∈ readingPair ρ ρ' :=
    pair_det (readingPair ρ ρ') fun r l => deriv l _ _ (equation r 0)
  have same : zeroJacobian symbols A sign p ρ = zeroJacobian symbols A sign p ρ' := jacobian
  refine ⟨same, ?_⟩
  have reciprocal : ((fun ρ x => (zeroJacobian symbols A sign p ρ x)⁻¹ : Readings (sourceAtlas symbols A) sign p),
      (fun ρ x => (zeroJacobian symbols A sign p ρ x)⁻¹ : Readings (sourceAtlas symbols A) sign p)) ∈
      readingPair ρ ρ' := by
    change (fun x => (zeroJacobian symbols A sign p ρ x)⁻¹) = fun x => (zeroJacobian symbols A sign p ρ' x)⁻¹
    rw [same]
  exact kept_coefficients (readingPair ρ ρ') rfl scalar deriv symbol equation (openRules_first symbols A sign p)
    (openRules_first symbols A sign p) (openRules_positive symbols A sign p) (openRules_positive symbols A sign p)
    reciprocal m

/-- Two readings with the same raw values have the same re-expanded raw functions.
Source: `04-calculus.tex:1018–1049,1086–1105`. -/
theorem seriesValue_retag {ρ ρ' : Reading (sourceAtlas symbols A) sign p}
    (values : ∀ s α, Reading.value s α ρ = Reading.value s α ρ') (clean : Bool) (α : Space p.val) :
    seriesValue symbols A clean sign p α ρ = seriesValue symbols A clean sign p α ρ' := by
  obtain ⟨_, kept⟩ := rawRules_kept symbols A sign p values
  have bound : 0 + p.val ≤ m := by
    have := p.isLt
    omega
  exact kept.run (exponentCoordinates m (ofPrefix p α)) 0 p.val bound (rawArray_pair values .main (mainLabels m clean)) 0

/-- At the last depth the raw functions of every source have a copy of each representative at every mark. -/
theorem sourceAtlas_last_copies (s : Source m q) (α : Space (Fin.last m).val) :
    ScalarCopiesAtMarks ((sourceAtlas symbols A s).raw sign ⟨Fin.last m, α⟩) := by
  show ScalarCopiesAtMarks (filledRaw (packetAtlas symbols A s) sign (PacketLabel.leaf m α))
  rw [filledRaw_leaf _ sign (nodes_pos S) α]
  intro _ t
  exact ⟨t, rfl, rfl, rfl⟩

/-- The re-expanded raw function of a leaf has a copy of each representative at every mark.
Source: `04-calculus.tex:90–109,1018–1049,1068–1076`. -/
theorem seriesLift_leaf_copies (clean : Bool) (hA : clean = true → A.tree.array.IsPositive) (ν : Space m) :
    ScalarCopiesAtMarks (seriesLift symbols A clean hA sign (PacketLabel.leaf m ν)) := by
  rintro ⟨ρ, single⟩ t
  have copies : ∀ s (α : Space (PacketLabel.leaf m ν).1.val),
      ScalarCopiesAtMarks ((sourceAtlas symbols A s).raw sign ⟨(PacketLabel.leaf m ν).1, α⟩) :=
    fun s α => sourceAtlas_last_copies symbols A sign s α
  have values : ∀ s α, Reading.value s α ρ = Reading.value s α (ρ.retag copies t) :=
    fun s α => (Reading.retag_value copies ρ t s α).symm
  obtain ⟨same, _⟩ := rawRules_kept symbols A sign _ values
  have regular : regularPoints symbols A sign (PacketLabel.leaf m ν).1 (ρ.retag copies t) =
      regularPoints symbols A sign (PacketLabel.leaf m ν).1 ρ := by
    unfold regularPoints
    rw [← same]
  have raw : rawDomain (readSet symbols A clean hA sign (PacketLabel.leaf m ν)) (ρ.retag copies t) =
      rawDomain (readSet symbols A clean hA sign (PacketLabel.leaf m ν)) ρ := by
    unfold rawDomain
    simp only [Reading.retag_domain]
  refine ⟨⟨ρ.retag copies t, Reading.retag_single copies single t⟩, rfl, ?_, ?_⟩
  · change rawDomain (readSet symbols A clean hA sign (PacketLabel.leaf m ν)) (ρ.retag copies t) ∩
        regularPoints symbols A sign (PacketLabel.leaf m ν).1 (ρ.retag copies t) =
      rawDomain (readSet symbols A clean hA sign (PacketLabel.leaf m ν)) ρ ∩
        regularPoints symbols A sign (PacketLabel.leaf m ν).1 ρ
    rw [raw, regular]
  · change seriesValue symbols A clean sign (PacketLabel.leaf m ν).1 (PacketLabel.leaf m ν).2 (ρ.retag copies t) =
      seriesValue symbols A clean sign (PacketLabel.leaf m ν).1 (PacketLabel.leaf m ν).2 ρ
    exact (seriesValue_retag symbols A sign _ values clean _).symm

/-- The leaf labels of a solved scalar have a copy of each representative at every mark.
Source: `04-calculus.tex:90–109,1018–1049,1068–1076`. -/
theorem scalarLabels_leaf_copies {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
    (G : LiftedImplicitGraph S R B) (clean : Bool) (hA : clean = true → A.tree.array.IsPositive) (ν : Space m) :
    ScalarCopiesAtMarks ((scalarLabels G A clean hA).raw sign (PacketLabel.leaf m ν)) := by
  show ScalarCopiesAtMarks (labelRaw _ A clean hA sign (PacketLabel.leaf m ν))
  rw [labelRaw_series _ A clean hA sign (leaf_not_kept S clean ν)]
  exact seriesLift_leaf_copies _ A sign clean hA ν

end Rules

#print axioms Reading.retag_domain
#print axioms Reading.retag_value
#print axioms rawRules_kept
#print axioms seriesValue_retag
#print axioms sourceAtlas_last_copies
#print axioms seriesLift_leaf_copies
#print axioms scalarLabels_leaf_copies

end Hilbert16.CleanRoom.Series
