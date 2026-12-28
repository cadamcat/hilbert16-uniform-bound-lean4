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
import Hilbert16.CleanRoom.Calculus.FormalRules
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.LabelPull
import Hilbert16.CleanRoom.Calculus.RawAdmissible
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawRules
import Hilbert16.CleanRoom.Calculus.RawTerminal
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.Calculus.SolvedMarkGerms
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The re-expanded raw functions at two marks

A re-expanded raw function is made from the raw functions of its sources by the coefficient rules, which act on each
reading alone: the functions of two readings with the same germ at a point form a subring which the rules keep, and the
Jacobian at the zero prefix is one of them. A reading of the sources at one mark, cut to the representatives whose
domains contain the point, has the same germs there as its copy at another mark, made of representatives with the same
germs. A label reads the raw functions of the equations of the Jacobian, so the cut reading is regular at the point,
and the re-expanded raw function takes the same values near the point at the reading and at the cut. So in the depth of
a band the labels of an old scalar are read at two marks where the scalar is and where the equations and the owning
derivative symbols in the unknowns of the earlier nodes are.
Source: `04-calculus.tex:90–109,356–402,968–977,1018–1049,1086–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
  Hilbert16.CleanRoom.JointGrowth
open Hilbert16.RetestCompatibility.DerivativePassive
open Hilbert16.Retest (CoefficientArray FlagExponent)
open scoped Topology

/-- The complex derivative in one coordinate keeps germs. -/
theorem wirt_germ {e : ℕ} (c : Fin e) {f g : ComplexSpace e → ℂ} {y : ComplexSpace e} (h : f =ᶠ[𝓝 y] g) :
    wirt c f =ᶠ[𝓝 y] wirt c g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with z hz
  simp only [wirt, slotD, hz]

section Germs

variable {Tag : Type} {m k N : ℕ} {F : FlagSignature m k} {b : Space N} {σ : Type} {At : σ → PacketAtlas Tag F N b}
  {sign : Bool} {p : Fin (m + 1)}

theorem mem_rawDomain {K : Finset (σ × Space p.val)} {ρ : Reading At sign p} {y : ComplexSpace (N + k)} :
    y ∈ rawDomain K ρ ↔ ∀ a ∈ K, y ∈ Reading.domain a.1 a.2 ρ :=
  mem_iInter₂

/-- The pairs of functions of readings which have the same germ at a point at two readings. -/
def germPair (y : ComplexSpace (N + k)) (ρ ρ' : Reading At sign p) :
    Subring (Readings At sign p × Readings At sign p) where
  carrier := {f | f.1 ρ =ᶠ[𝓝 y] f.2 ρ'}
  mul_mem' {f g} hf hg := show (f * g).1 ρ =ᶠ[𝓝 y] (f * g).2 ρ' from
    (show f.1 ρ =ᶠ[𝓝 y] f.2 ρ' from hf).mul (show g.1 ρ =ᶠ[𝓝 y] g.2 ρ' from hg)
  one_mem' := EventuallyEq.rfl
  add_mem' {f g} hf hg := show (f + g).1 ρ =ᶠ[𝓝 y] (f + g).2 ρ' from
    (show f.1 ρ =ᶠ[𝓝 y] f.2 ρ' from hf).add (show g.1 ρ =ᶠ[𝓝 y] g.2 ρ' from hg)
  zero_mem' := EventuallyEq.rfl
  neg_mem' {f} hf := show (-f).1 ρ =ᶠ[𝓝 y] (-f).2 ρ' from (show f.1 ρ =ᶠ[𝓝 y] f.2 ρ' from hf).neg

theorem mem_germPair {y : ComplexSpace (N + k)} {ρ ρ' : Reading At sign p} {f f' : Readings At sign p} :
    (f, f') ∈ germPair y ρ ρ' ↔ f ρ =ᶠ[𝓝 y] f' ρ' := Iff.rfl

/-- The arrays of raw functions of two readings whose raw functions have the same germs at a point are related. -/
theorem rawArray_germ {y : ComplexSpace (N + k)} {ρ ρ' : Reading At sign p}
    (values : ∀ s α, Reading.value s α ρ =ᶠ[𝓝 y] Reading.value s α ρ') (s : σ) (L : Set (FlagExponent m)) :
    (rawArray At sign p s L, rawArray At sign p s L) ∈ pairArrays m (germPair y ρ ρ') := fun ν => by
  change ((rawArray At sign p s L).coeff ν, (rawArray At sign p s L).coeff ν) ∈ germPair y ρ ρ'
  by_cases hν : ν ∈ reachable (At s).tree sign p.val ∩ L
  · rw [rawArray_of_mem hν]
    exact values s _
  · rw [rawArray_of_notMem hν]
    exact (germPair y ρ ρ').zero_mem

/-- A reading cut to the representatives of the kept sources whose domains contain a point. -/
def Reading.cut (ρ : Reading At sign p) (keep : σ → Prop) (y : ComplexSpace (N + k)) : Reading At sign p where
  tag := ρ.tag
  rep s α := {r | r ∈ ρ.rep s α ∧ keep s ∧ y ∈ ((At s).raw sign ⟨p, α⟩).domain r}
  same s α r hr := ρ.same s α r hr.1

theorem Reading.cut_domain (ρ : Reading At sign p) {keep : σ → Prop} {y : ComplexSpace (N + k)} {s : σ}
    {α : Space p.val} (hs : keep s) : y ∈ Reading.domain s α (ρ.cut keep y) ↔ y ∈ Reading.domain s α ρ := by
  constructor
  · rintro ⟨r, hr, hy⟩
    exact ⟨r, hr.1, hy⟩
  · rintro ⟨r, hr, hy⟩
    exact ⟨r, ⟨hr, hs, hy⟩, hy⟩

/-- The copies at another mark, with the same germs at a point, of the representatives of the kept sources whose
domains contain the point. -/
def Reading.copy (ρ : Reading At sign p) {keep : σ → Prop} {t' : Tag} {y : ComplexSpace (N + k)}
    (copies : ∀ s, keep s → ∀ α : Space p.val, SameGermAt ((At s).raw sign ⟨p, α⟩) ρ.tag t' y) :
    Reading At sign p where
  tag := t'
  rep s α := {r' | ∃ r, ∃ hr : r ∈ ρ.rep s α, ∃ hs : keep s, ∃ hy : y ∈ ((At s).raw sign ⟨p, α⟩).domain r,
    r' = (copies s hs α ⟨r, hy, ρ.same s α r hr⟩).choose.representative}
  same s α r' := by
    rintro ⟨r, hr, hs, hy, rfl⟩
    exact (copies s hs α ⟨r, hy, ρ.same s α r hr⟩).choose.same_lift

section Copy

variable {keep : σ → Prop} {t' : Tag} {y : ComplexSpace (N + k)}

theorem Reading.copy_domain (ρ : Reading At sign p)
    (copies : ∀ s, keep s → ∀ α : Space p.val, SameGermAt ((At s).raw sign ⟨p, α⟩) ρ.tag t' y) {s : σ}
    {α : Space p.val} (hs : keep s) (h : y ∈ Reading.domain s α ρ) : y ∈ Reading.domain s α (ρ.copy copies) := by
  obtain ⟨r, hr, hy⟩ := h
  exact ⟨_, ⟨r, hr, hs, hy, rfl⟩, (copies s hs α ⟨r, hy, ρ.same s α r hr⟩).choose.contains⟩

theorem Reading.copy_single {ρ : Reading At sign p} (single : ρ.Single)
    (copies : ∀ s, keep s → ∀ α : Space p.val, SameGermAt ((At s).raw sign ⟨p, α⟩) ρ.tag t' y) :
    (ρ.copy copies).Single := by
  intro s α a ha c hc
  obtain ⟨r, hr, hs, hy, rfl⟩ := ha
  obtain ⟨r₂, hr₂, hs₂, hy₂, rfl⟩ := hc
  obtain rfl := single s α hr hr₂
  rfl

/-- The cut reading and its copy have the same germs of all raw functions at the point. -/
theorem Reading.copy_values (ρ : Reading At sign p)
    (copies : ∀ s, keep s → ∀ α : Space p.val, SameGermAt ((At s).raw sign ⟨p, α⟩) ρ.tag t' y) (s : σ)
    (α : Space p.val) : Reading.value s α (ρ.cut keep y) =ᶠ[𝓝 y] Reading.value s α (ρ.copy copies) := by
  by_cases h : keep s ∧ y ∈ Reading.domain s α ρ
  · obtain ⟨hs, r, hr, hy⟩ := h
    have hr₀ : r ∈ (ρ.cut keep y).rep s α := ⟨hr, hs, hy⟩
    have hr' : (copies s hs α ⟨r, hy, ρ.same s α r hr⟩).choose.representative ∈ (ρ.copy copies).rep s α :=
      ⟨r, hr, hs, hy, rfl⟩
    have e₀ := eventuallyEq_of_mem ((((At s).raw sign ⟨p, α⟩).domain_open r).mem_nhds hy) (Reading.value_eq hr₀)
    have e' := eventuallyEq_of_mem ((((At s).raw sign ⟨p, α⟩).domain_open _).mem_nhds
      (copies s hs α ⟨r, hy, ρ.same s α r hr⟩).choose.contains) (Reading.value_eq hr')
    exact e₀.trans ((copies s hs α ⟨r, hy, ρ.same s α r hr⟩).choose_spec.trans e'.symm)
  · have zero (ρ₀ : Reading At sign p) (empty : ∀ r, r ∉ ρ₀.rep s α) : Reading.value s α ρ₀ = fun _ => 0 := by
      funext z
      have hz : z ∉ Reading.domain s α ρ₀ := fun ⟨r, hr, _⟩ => empty r hr
      simp only [Reading.value, dite_eq_right hz]
    refine EventuallyEq.of_eq ((zero (ρ.cut keep y) fun r hr => h ⟨hr.2.1, r, hr.1, hr.2.2⟩).trans
      (zero (ρ.copy copies) fun r' hr' => ?_).symm)
    obtain ⟨r, hr, hs, hy, _⟩ := hr'
    exact h ⟨hs, r, hr, hy⟩

end Copy

end Germs

section Rules

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (sign : Bool)
  (p : Fin (m + 1))

/-- The rules over the raw functions keep the functions with the same germ at a point at two readings whose raw
functions have, and the Jacobian at the zero prefix is one of them. Source: `04-calculus.tex:356–402,968–977,1018–1049`. -/
theorem rawRules_germ {y : ComplexSpace ((n + q) + k)} {ρ ρ' : Reading (sourceAtlas symbols A) sign p}
    (values : ∀ s α, Reading.value s α ρ =ᶠ[𝓝 y] Reading.value s α ρ') :
    zeroJacobian symbols A sign p ρ =ᶠ[𝓝 y] zeroJacobian symbols A sign p ρ' ∧
      Kept (rawRules symbols A sign p) (rawRules symbols A sign p) m (pairArrays m (germPair y ρ ρ')) := by
  have scalar (c : ℂ) : ((openRules symbols A sign p).scalar c, (openRules symbols A sign p).scalar c) ∈
      germPair y ρ ρ' := EventuallyEq.rfl
  have deriv (i : Fin q) (x x' : Readings (sourceAtlas symbols A) sign p) (h : (x, x') ∈ germPair y ρ ρ') :
      ((openRules symbols A sign p).deriv i x, (openRules symbols A sign p).deriv i x') ∈ germPair y ρ ρ' :=
    wirt_germ (unknownCoordinate n k i) (show x ρ =ᶠ[𝓝 y] x' ρ' from h)
  have const (c : ℂ) : (CoefficientArray.constantHom m (Readings (sourceAtlas symbols A) sign p) (fun _ _ => c),
      CoefficientArray.constantHom m (Readings (sourceAtlas symbols A) sign p) (fun _ _ => c)) ∈
      pairArrays m (germPair y ρ ρ') :=
    pair_constant (show ((fun _ _ => c : Readings (sourceAtlas symbols A) sign p),
      (fun _ _ => c : Readings (sourceAtlas symbols A) sign p)) ∈ germPair y ρ ρ' from EventuallyEq.rfl)
  have symbol (j : Fin m) (i : Fin q) :
      ((openRules symbols A sign p).symbol j i, (openRules symbols A sign p).symbol j i) ∈
        pairArrays m (germPair y ρ ρ') := by
    by_cases hj : j.val < p.val
    · rw [openRules_symbol symbols A sign p hj]
      exact pair_mul _ (const _) (pair_sub _ (rawArray_germ values _ _) (pair_mul _ (const _) (rawArray_germ values _ _)))
    · rw [openRules_symbol_late symbols A sign p hj]
      exact (pairArrays m (germPair y ρ ρ')).zero_mem
  have equation (r : Fin q) :
      ((openRules symbols A sign p).equation r, (openRules symbols A sign p).equation r) ∈
        pairArrays m (germPair y ρ ρ') :=
    rawArray_germ values _ _
  have jacobian : (zeroJacobian symbols A sign p, zeroJacobian symbols A sign p) ∈ germPair y ρ ρ' :=
    pair_det (germPair y ρ ρ') fun r l => deriv l _ _ (equation r 0)
  have same : zeroJacobian symbols A sign p ρ =ᶠ[𝓝 y] zeroJacobian symbols A sign p ρ' := jacobian
  refine ⟨same, ?_⟩
  have reciprocal : ((fun ρ x => (zeroJacobian symbols A sign p ρ x)⁻¹ : Readings (sourceAtlas symbols A) sign p),
      (fun ρ x => (zeroJacobian symbols A sign p ρ x)⁻¹ : Readings (sourceAtlas symbols A) sign p)) ∈
      germPair y ρ ρ' := by
    change (fun x => (zeroJacobian symbols A sign p ρ x)⁻¹) =ᶠ[𝓝 y] fun x => (zeroJacobian symbols A sign p ρ' x)⁻¹
    filter_upwards [same] with z hz
    simp only [hz]
  exact kept_coefficients (germPair y ρ ρ') rfl scalar deriv symbol equation (openRules_first symbols A sign p)
    (openRules_first symbols A sign p) (openRules_positive symbols A sign p) (openRules_positive symbols A sign p)
    reciprocal m

/-- Two readings whose raw functions have the same germs at a point have re-expanded raw functions with the same germs
there. Source: `04-calculus.tex:1018–1049,1086–1105`. -/
theorem seriesValue_germ {y : ComplexSpace ((n + q) + k)} {ρ ρ' : Reading (sourceAtlas symbols A) sign p}
    (values : ∀ s α, Reading.value s α ρ =ᶠ[𝓝 y] Reading.value s α ρ') (clean : Bool) (α : Space p.val) :
    seriesValue symbols A clean sign p α ρ =ᶠ[𝓝 y] seriesValue symbols A clean sign p α ρ' := by
  obtain ⟨_, kept⟩ := rawRules_germ symbols A sign p values
  have bound : 0 + p.val ≤ m := by
    have := p.isLt
    omega
  exact kept.run (exponentCoordinates m (ofPrefix p α)) 0 p.val bound (rawArray_germ values .main (mainLabels m clean)) 0

end Rules

section Labels

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean : Bool)
  (hA : clean = true → A.tree.array.IsPositive)

/-- A re-expanded raw function has the same germs at two marks at a point where the raw functions of the sources which
its depth reads have. Source: `04-calculus.tex:90–109,1018–1049,1086–1105`. -/
theorem seriesLift_sameGermAt (sign : Bool) (x : PacketLabel m) {t t' : Tag} {y : ComplexSpace ((n + q) + k)}
    (sources : ∀ s, Source.At x.1.val s → ∀ α : Space x.1.val,
      SameGermAt ((sourceAtlas symbols A s).raw sign ⟨x.1, α⟩) t t' y) :
    SameGermAt (seriesLift symbols A clean hA sign x) t t' y := by
  rintro ⟨⟨ρ, single⟩, contains, tag⟩
  obtain rfl : ρ.tag = t := tag
  have reads := (readSet_spec symbols A clean hA sign x).1
  have jacobian := readSet_jacobian symbols A clean hA sign x
  have hy : y ∈ rawDomain (readSet symbols A clean hA sign x) ρ ∩ regularPoints symbols A sign x.1 ρ := contains
  have read (a : Source m q × Space x.1.val) (ha : a ∈ readSet symbols A clean hA sign x) :
      Source.At x.1.val a.1 ∧ y ∈ Reading.domain a.1 a.2 ρ :=
    ⟨(readSet_old symbols A clean hA sign x (Finset.mem_coe.mpr ha)).1, mem_rawDomain.mp hy.1 a ha⟩
  have in₀ : y ∈ rawDomain (readSet symbols A clean hA sign x) (ρ.cut (Source.At x.1.val) y) :=
    mem_rawDomain.mpr fun a ha => (ρ.cut_domain (read a ha).1).mpr (read a ha).2
  have in' : y ∈ rawDomain (readSet symbols A clean hA sign x) (ρ.copy sources) :=
    mem_rawDomain.mpr fun a ha => ρ.copy_domain sources (read a ha).1 (read a ha).2
  have J₀ : zeroJacobian symbols A sign x.1 (ρ.cut (Source.At x.1.val) y) y = zeroJacobian symbols A sign x.1 ρ y :=
    jacobian.agree (ρ.cut (Source.At x.1.val) y) ρ rfl ⟨⟨in₀, mem_univ y⟩, hy.1, mem_univ y⟩
  have values := ρ.copy_values sources
  obtain ⟨J', _⟩ := rawRules_germ symbols A sign x.1 values
  have reg₀ : y ∈ regularPoints symbols A sign x.1 (ρ.cut (Source.At x.1.val) y) := by
    change zeroJacobian symbols A sign x.1 (ρ.cut (Source.At x.1.val) y) y ≠ 0
    rw [J₀]
    exact hy.2
  have reg' : y ∈ regularPoints symbols A sign x.1 (ρ.copy sources) := by
    change zeroJacobian symbols A sign x.1 (ρ.copy sources) y ≠ 0
    rw [← J'.eq_of_nhds, J₀]
    exact hy.2
  refine ⟨⟨⟨ρ.copy sources, Reading.copy_single single sources⟩,
    show y ∈ rawDomain (readSet symbols A clean hA sign x) (ρ.copy sources) ∩
      regularPoints symbols A sign x.1 (ρ.copy sources) from ⟨in', reg'⟩, rfl⟩, ?_⟩
  have near : (rawDomain (readSet symbols A clean hA sign x) ρ ∩ regularPoints symbols A sign x.1 ρ) ∩
      (rawDomain (readSet symbols A clean hA sign x) (ρ.cut (Source.At x.1.val) y) ∩
        regularPoints symbols A sign x.1 (ρ.cut (Source.At x.1.val) y)) ∈ 𝓝 y :=
    ((reads.isOpen ρ).inter (reads.isOpen (ρ.cut (Source.At x.1.val) y))).mem_nhds ⟨hy, in₀, reg₀⟩
  exact (eventuallyEq_of_mem near (reads.agree ρ (ρ.cut (Source.At x.1.val) y) rfl)).trans (seriesValue_germ symbols A sign x.1 values clean x.2)

/-- In the depth of a band, a raw function of the solved slot has the same germs at two marks at a point where the
old scalar, the equations and the owning derivative symbols in the unknowns of the earlier nodes have.
Source: `04-calculus.tex:90–109,356–402,1018–1049,1086–1105`. -/
theorem labelRaw_band (sign : Bool) (j : Fin m) {t t' : Tag} {y : ComplexSpace ((n + q) + k)}
    (main : ∀ α : PacketLabel m, α.1.val = j.val → SameGermAt (A.raw sign α) t t' y)
    (equations : ∀ (r : Fin q) (α : PacketLabel m), α.1.val = j.val → SameGermAt ((P.equation r).raw sign α) t t' y)
    (owning : ∀ i : Fin m, i.val < j.val → ∀ (r : Fin q) (imaginary : Bool) (α : PacketLabel m), α.1.val = j.val →
      SameGermAt ((symbols i (unknownDerivativeSlot n k r imaginary)).atlas.raw sign α) t t' y)
    (α : PacketLabel m) (hα : α.1.val = j.val) : SameGermAt (labelRaw symbols A clean hA sign α) t t' y := by
  by_cases h : Kept₀ clean α
  · rw [labelRaw_kept symbols A clean hA sign h]
    exact main α hα
  · rw [labelRaw_series symbols A clean hA sign h]
    refine seriesLift_sameGermAt symbols A clean hA sign α fun s hs β => ?_
    obtain ⟨d, a⟩ := α
    obtain rfl : d = j.castSucc := Fin.ext hα
    dsimp only at hs β ⊢
    rw [sourceAtlas_band]
    cases s with
    | main => exact main _ rfl
    | equation r => exact equations r _ rfl
    | symbol i r imaginary => exact owning i hs r imaginary _ rfl

end Labels

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u}

/-- **LabelsReadAt** for the re-expanded raw functions of an old scalar and of its backgrounds.
Source: `04-calculus.tex:90–109,223–241,356–402,1018–1049,1086–1105`. -/
theorem scalarLabels_readAt {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}
    {B : RealOrdinaryBranch R.problem} (G : LiftedImplicitGraph S R B)
    (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool) (hC : clean = true → C.tree.array.IsPositive) :
    LabelsReadAt G C (scalarLabels G C.toPacketAtlas clean hC) (backgroundLabels G C) := by
  intro sign j t t' x _ equations symbols scalar
  have owning : ∀ i : Fin m, i.val < j.val → ∀ (r : Fin q) (imaginary : Bool) (α : PacketLabel m), α.1.val = j.val →
      SameGermAt ((retainedSymbols S.context S.contextData i (unknownDerivativeSlot n k r imaginary)).atlas.raw sign α)
        t t' x :=
    fun i hi r imaginary α hα => symbols ⟨⟨i, hi⟩, r, imaginary, ⟨α, hα⟩⟩
  have equations : ∀ (r : Fin q) (α : PacketLabel m), α.1.val = j.val → SameGermAt ((P.equation r).raw sign α) t t' x :=
    fun r => (equations r).raw
  exact ⟨fun α hα => labelRaw_band (retainedSymbols S.context S.contextData) C.toPacketAtlas clean hC sign j
      (fun α hα => scalar.raw α hα) equations owning α hα,
    fun l α hα => labelRaw_band (retainedSymbols S.context S.contextData) (C.backgroundAtlas l) true
      (fun _ => C.background_positive l) sign j (fun α hα => scalar.backgroundRaw l α hα) equations owning α hα⟩

#print axioms wirt_germ
#print axioms rawRules_germ
#print axioms seriesValue_germ
#print axioms seriesLift_sameGermAt
#print axioms labelRaw_band
#print axioms scalarLabels_readAt

end Hilbert16.CleanRoom.Series
