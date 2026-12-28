import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.ChartRing
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawRules
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # A re-expanded raw function reads finitely many old raw functions

A function of a reading and a point of the old chart is admissible over finitely many old raw functions when on their
common domain it is smooth, agrees for readings of equal tag, and does not depend on the discarded free inputs. The
admissible functions form a ring with the independent derivatives in the ordinary coordinates. Where the Jacobian of
the equations does not vanish its reciprocal is admissible. So every re-expanded raw function is admissible.
Source: `04-calculus.tex:95–109,356–402,1018–1049,1086–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {Tag : Type} {m k : ℕ} {F : FlagSignature m k}

section General

variable {N : ℕ} {b : Space N} {σ : Type} {At : σ → PacketAtlas Tag F N b} {sign : Bool} {p : Fin (m + 1)}

/-- The common domain of finitely many raw functions under a reading. -/
def rawDomain (K : Finset (σ × Space p.val)) (ρ : Reading At sign p) : Set (ComplexSpace (N + k)) :=
  ⋂ x ∈ K, Reading.domain x.1 x.2 ρ

theorem rawDomain_open (K : Finset (σ × Space p.val)) (ρ : Reading At sign p) : IsOpen (rawDomain K ρ) :=
  isOpen_biInter_finset fun x _ => Reading.domain_open x.1 x.2 ρ

theorem rawDomain_anti {K K' : Finset (σ × Space p.val)} (h : K ⊆ K') (ρ : Reading At sign p) :
    rawDomain K' ρ ⊆ rawDomain K ρ := biInter_subset_biInter_left h

/-- An admissible function over finitely many raw functions, inside a given set of points for every reading.
Source: `04-calculus.tex:95–109`. -/
structure Reads (Ω : Reading At sign p → Set (ComplexSpace (N + k))) (K : Finset (σ × Space p.val))
    (f : Readings At sign p) : Prop where
  isOpen : ∀ ρ, IsOpen (rawDomain K ρ ∩ Ω ρ)
  smooth : ∀ ρ, ∀ x ∈ rawDomain K ρ ∩ Ω ρ, SmoothAt (f ρ) x
  agree : ∀ ρ ρ' : Reading At sign p, ρ.tag = ρ'.tag →
    EqOn (f ρ) (f ρ') ((rawDomain K ρ ∩ Ω ρ) ∩ (rawDomain K ρ' ∩ Ω ρ'))
  independent : ∀ ρ, ρ.Single → ∀ x y, x ∈ rawDomain K ρ ∩ Ω ρ → y ∈ rawDomain K ρ ∩ Ω ρ →
    (∀ i : Fin N, x (Fin.castAdd k i) = y (Fin.castAdd k i)) →
    (∀ l : Fin k, p.val ≤ (F.freeNode l).val → x (Fin.natAdd N l) = y (Fin.natAdd N l)) → f ρ x = f ρ y

variable {Ω : Reading At sign p → Set (ComplexSpace (N + k))}

theorem Reads.mono {K K' : Finset (σ × Space p.val)} {f : Readings At sign p} (h : Reads Ω K f) (sub : K ⊆ K') :
    Reads Ω K' f := by
  have le (ρ : Reading At sign p) : rawDomain K' ρ ∩ Ω ρ ⊆ rawDomain K ρ ∩ Ω ρ :=
    inter_subset_inter_left _ (rawDomain_anti sub ρ)
  refine ⟨fun ρ => ?_, fun ρ x hx => h.smooth ρ x (le ρ hx), fun ρ ρ' e => (h.agree ρ ρ' e).mono
    (inter_subset_inter (le ρ) (le ρ')), fun ρ one x y hx hy => h.independent ρ one x y (le ρ hx) (le ρ hy)⟩
  have : rawDomain K' ρ ∩ Ω ρ = rawDomain K' ρ ∩ (rawDomain K ρ ∩ Ω ρ) := by
    rw [← inter_assoc, inter_eq_left.mpr (rawDomain_anti sub ρ)]
  rw [this]
  exact (rawDomain_open K' ρ).inter (h.isOpen ρ)

theorem Reads.restrict {K : Finset (σ × Space p.val)} {f : Readings At sign p} (h : Reads (fun _ => univ) K f)
    {K₀ : Finset (σ × Space p.val)} (base : ∀ ρ, IsOpen (rawDomain K₀ ρ ∩ Ω ρ)) [DecidableEq (σ × Space p.val)] :
    Reads Ω (K₀ ∪ K) f := by
  have le (ρ : Reading At sign p) : rawDomain (K₀ ∪ K) ρ ∩ Ω ρ ⊆ rawDomain K ρ ∩ univ := fun x hx =>
    ⟨rawDomain_anti Finset.subset_union_right ρ hx.1, trivial⟩
  refine ⟨fun ρ => ?_, fun ρ x hx => h.smooth ρ x (le ρ hx), fun ρ ρ' e => (h.agree ρ ρ' e).mono
    (inter_subset_inter (le ρ) (le ρ')), fun ρ one x y hx hy => h.independent ρ one x y (le ρ hx) (le ρ hy)⟩
  have : rawDomain (K₀ ∪ K) ρ ∩ Ω ρ = rawDomain (K₀ ∪ K) ρ ∩ (rawDomain K₀ ρ ∩ Ω ρ) := by
    rw [← inter_assoc, inter_eq_left.mpr (rawDomain_anti Finset.subset_union_left ρ)]
  rw [this]
  exact (rawDomain_open _ ρ).inter (base ρ)

/-- The functions which are admissible over finitely many raw functions of a given set form a ring. -/
def readsRing (T : Set (σ × Space p.val)) (Ω : Reading At sign p → Set (ComplexSpace (N + k)))
    (base : ∃ K : Finset (σ × Space p.val), ↑K ⊆ T ∧ ∀ ρ, IsOpen (rawDomain K ρ ∩ Ω ρ)) : Subring (Readings At sign p) where
  carrier := {f | ∃ K : Finset (σ × Space p.val), ↑K ⊆ T ∧ Reads Ω K f}
  one_mem' := by
    obtain ⟨K, old, h⟩ := base
    exact ⟨K, old, h, fun _ _ _ => contDiffAt_const, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
  zero_mem' := by
    obtain ⟨K, old, h⟩ := base
    exact ⟨K, old, h, fun _ _ _ => contDiffAt_const, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
  mul_mem' := by
    classical
    rintro f g ⟨K, old, hf⟩ ⟨L, old', hg⟩
    have a := hf.mono (Finset.subset_union_left (s₂ := L))
    have b := hg.mono (Finset.subset_union_right (s₁ := K))
    exact ⟨K ∪ L, (Finset.coe_union K L).trans_subset (union_subset old old'), a.isOpen, fun ρ x hx => (a.smooth ρ x hx).mul (b.smooth ρ x hx),
      fun ρ ρ' e x hx => congrArg₂ (· * ·) (a.agree ρ ρ' e hx) (b.agree ρ ρ' e hx),
      fun ρ one x y hx hy h1 h2 => congrArg₂ (· * ·) (a.independent ρ one x y hx hy h1 h2) (b.independent ρ one x y hx hy h1 h2)⟩
  add_mem' := by
    classical
    rintro f g ⟨K, old, hf⟩ ⟨L, old', hg⟩
    have a := hf.mono (Finset.subset_union_left (s₂ := L))
    have b := hg.mono (Finset.subset_union_right (s₁ := K))
    exact ⟨K ∪ L, (Finset.coe_union K L).trans_subset (union_subset old old'), a.isOpen, fun ρ x hx => (a.smooth ρ x hx).add (b.smooth ρ x hx),
      fun ρ ρ' e x hx => congrArg₂ (· + ·) (a.agree ρ ρ' e hx) (b.agree ρ ρ' e hx),
      fun ρ one x y hx hy h1 h2 => congrArg₂ (· + ·) (a.independent ρ one x y hx hy h1 h2) (b.independent ρ one x y hx hy h1 h2)⟩
  neg_mem' := by
    rintro f ⟨K, old, hf⟩
    exact ⟨K, old, hf.isOpen, fun ρ x hx => (hf.smooth ρ x hx).neg, fun ρ ρ' e x hx => congrArg Neg.neg (hf.agree ρ ρ' e hx),
      fun ρ one x y hx hy h1 h2 => congrArg Neg.neg (hf.independent ρ one x y hx hy h1 h2)⟩

theorem reads_const {T : Set (σ × Space p.val)}
    (base : ∃ K : Finset (σ × Space p.val), ↑K ⊆ T ∧ ∀ ρ, IsOpen (rawDomain K ρ ∩ Ω ρ)) (c : ℂ) :
    (fun _ _ => c : Readings At sign p) ∈ readsRing T Ω base := by
  obtain ⟨K, old, h⟩ := base
  exact ⟨K, old, h, fun _ _ _ => contDiffAt_const, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

/-- A raw function is admissible over itself. -/
theorem reads_value (s : σ) (α : Space p.val) : Reads (fun _ => univ) {(s, α)} (Reading.value (At := At) (sign := sign) s α) := by
  have dom (ρ : Reading At sign p) : rawDomain {(s, α)} ρ = Reading.domain s α ρ := by simp [rawDomain]
  refine ⟨fun ρ => (rawDomain_open _ ρ).inter isOpen_univ, fun ρ x hx => ?_, fun ρ ρ' e x hx => ?_, fun ρ one x y hx hy h1 h2 => ?_⟩
  · rw [dom] at hx
    exact Reading.value_smooth hx.1
  · rw [dom, dom] at hx
    obtain ⟨⟨⟨r, hr, xr⟩, _⟩, ⟨r', hr', xr'⟩, _⟩ := hx
    rw [Reading.value_eq hr xr, Reading.value_eq hr' xr']
    exact ((At s).raw sign ⟨p, α⟩).overlap r r' ((ρ.same s α r hr).trans (e.trans (ρ'.same s α r' hr').symm)) ⟨xr, xr'⟩
  · rw [dom] at hx hy
    obtain ⟨⟨r, hr, xr⟩, _⟩ := hx
    obtain ⟨⟨r', hr', yr⟩, _⟩ := hy
    obtain rfl := one s α hr hr'
    rw [Reading.value_eq hr xr, Reading.value_eq hr yr]
    exact (At s).raw_independent sign ⟨p, α⟩ r x y xr yr h1 h2

/-- Equal values on parallel short segments have equal directional derivatives. -/
theorem fderiv_parallel {d : ℕ} {f : ComplexSpace d → ℂ} {x y w : ComplexSpace d} {D : Set (ComplexSpace d)} (hD : IsOpen D)
    (hx : x ∈ D) (hy : y ∈ D) (fx : DifferentiableAt ℝ f x) (fy : DifferentiableAt ℝ f y)
    (h : ∀ t : ℝ, x + t • w ∈ D → y + t • w ∈ D → f (x + t • w) = f (y + t • w)) : fderiv ℝ f x w = fderiv ℝ f y w := by
  have line (z : ComplexSpace d) (hz : DifferentiableAt ℝ f z) : HasDerivAt (fun t : ℝ => f (z + t • w)) (fderiv ℝ f z w) 0 := by
    have inner : HasDerivAt (fun t : ℝ => z + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
    have outer : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero]
      exact hz.hasFDerivAt
    exact outer.comp_hasDerivAt (0 : ℝ) inner
  have near (z : ComplexSpace d) (hz : z ∈ D) : ∀ᶠ t : ℝ in 𝓝 0, z + t • w ∈ D := by
    have : ContinuousAt (fun t : ℝ => z + t • w) 0 := by fun_prop
    exact this.eventually (hD.mem_nhds (by simpa using hz))
  refine (line x fx).unique ((line y fy).congr_of_eventuallyEq ?_)
  filter_upwards [near x hx, near y hy] with t h1 h2
  exact h t h1 h2

/-- The independent derivatives in an ordinary coordinate are admissible. -/
theorem Reads.wirt {K : Finset (σ × Space p.val)} {f : Readings At sign p} (h : Reads Ω K f) (c : Fin N) :
    Reads Ω K fun ρ => Series.wirt (Fin.castAdd k c) (f ρ) := by
  refine ⟨h.isOpen, fun ρ x hx => (h.smooth ρ x hx).wirt _, fun ρ ρ' e x hx => ?_, fun ρ one x y hx hy h1 h2 => ?_⟩
  · have near : f ρ =ᶠ[𝓝 x] f ρ' := by
      filter_upwards [((h.isOpen ρ).inter (h.isOpen ρ')).mem_nhds hx] with y hy
      exact h.agree ρ ρ' e hy
    exact (wirt_congr near _).eq_of_nhds
  · have slot (im : Bool) : slotD (Fin.castAdd k c, im) (f ρ) x = slotD (Fin.castAdd k c, im) (f ρ) y := by
      refine fderiv_parallel (h.isOpen ρ) hx hy ((h.smooth ρ x hx).differentiableAt (by simp))
        ((h.smooth ρ y hy).differentiableAt (by simp)) fun t hx' hy' => h.independent ρ one _ _ hx' hy' (fun i => ?_) fun l hl => ?_
      · simp only [Pi.add_apply, h1 i]
      · simp only [Pi.add_apply, h2 l hl]
    simp only [Series.wirt, slot]

/-- The reciprocal of an admissible function where it does not vanish. -/
theorem Reads.inv {K : Finset (σ × Space p.val)} {f : Readings At sign p} (h : Reads Ω K f)
    (nz : ∀ ρ, ∀ x ∈ Ω ρ, f ρ x ≠ 0) : Reads Ω K fun ρ x => (f ρ x)⁻¹ :=
  ⟨h.isOpen, fun ρ x hx => (h.smooth ρ x hx).inv' (nz ρ x hx.2), fun ρ ρ' e x hx => congrArg _ (h.agree ρ ρ' e hx),
    fun ρ one x y hx hy h1 h2 => congrArg _ (h.independent ρ one x y hx hy h1 h2)⟩

end General

variable {n q : ℕ} {b : Space n} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (sign : Bool) (p : Fin (m + 1))
  (clean : Bool)

/-- The points where the Jacobian of the equations does not vanish. -/
def regularPoints (ρ : Reading (sourceAtlas symbols A) sign p) : Set (ComplexSpace ((n + q) + k)) :=
  {x | zeroJacobian symbols A sign p ρ x ≠ 0}

/-- One raw function which is read lies in the read labels. -/
theorem singleton_old {s : Source m q} (hs : Source.At p.val s) {ν : FlagExponent m}
    (hν : ν ∈ readLabels symbols A clean sign s p.val) :
    (({(s, prefixOf p ν)} : Finset (Source m q × Space p.val)) : Set (Source m q × Space p.val)) ⊆
      oldLabels symbols A clean sign p := by
  rw [Finset.coe_singleton, singleton_subset_iff]
  exact mem_oldLabels symbols A hs hν

/-- The Jacobian at the zero prefix is admissible. -/
theorem jacobian_reads : ∃ K : Finset (Source m q × Space p.val), ↑K ⊆ oldLabels symbols A clean sign p ∧
    Reads (fun _ => univ) K (zeroJacobian symbols A sign p) := by
  have base : ∃ K : Finset (Source m q × Space p.val), ↑K ⊆ oldLabels symbols A clean sign p ∧
      ∀ ρ : Reading (sourceAtlas symbols A) sign p, IsOpen (rawDomain K ρ ∩ (fun _ => univ) ρ) :=
    ⟨∅, by simp, fun ρ => (rawDomain_open _ ρ).inter isOpen_univ⟩
  refine det_mem (readsRing _ _ base) fun r l => ?_
  obtain ⟨K, old, h⟩ := (rawArray_coefficient (At := sourceAtlas symbols A) (sign := sign) (p := p) (readsRing _ _ base)
    (s := .equation r) (L := nonnegExponents m) fun ν hν =>
      ⟨_, singleton_old symbols A sign p clean (s := .equation r) trivial hν, reads_value _ _⟩) 0
  exact ⟨K, old, h.wirt (Fin.natAdd n l)⟩

theorem regular_open : ∃ K : Finset (Source m q × Space p.val), ↑K ⊆ oldLabels symbols A clean sign p ∧
    ∀ ρ, IsOpen (rawDomain K ρ ∩ regularPoints symbols A sign p ρ) := by
  obtain ⟨K, old, h⟩ := jacobian_reads symbols A sign p clean
  refine ⟨K, old, fun ρ => ?_⟩
  have cont : ContinuousOn (zeroJacobian symbols A sign p ρ) (rawDomain K ρ) := fun x hx =>
    (h.smooth ρ x ⟨hx, trivial⟩).continuousAt.continuousWithinAt
  exact cont.isOpen_inter_preimage (rawDomain_open K ρ) isOpen_ne

/-- The rules keep the arrays with admissible coefficients. Source: `04-calculus.tex:356–402,1018–1049`. -/
theorem reads_closed (d : ℕ) : Closed (rawRules symbols A sign p) d
    (coefficientSubring m (readsRing (oldLabels symbols A clean sign p) (regularPoints symbols A sign p)
      (regular_open symbols A sign p clean))) := by
  classical
  let T := readsRing (oldLabels symbols A clean sign p) (regularPoints symbols A sign p) (regular_open symbols A sign p clean)
  obtain ⟨K₀, old₀, base⟩ := regular_open symbols A sign p clean
  have raw (s : Source m q) (hs : Source.At p.val s) :
      rawArray (sourceAtlas symbols A) sign p s (sourceLabels clean s) ∈ coefficientSubring m T :=
    rawArray_coefficient T fun ν hν => ⟨K₀ ∪ {(s, prefixOf p ν)}, (Finset.coe_union _ _).trans_subset
      (union_subset old₀ (singleton_old symbols A sign p clean hs hν)), (reads_value s (prefixOf p ν)).restrict base⟩
  have scalar (c : ℂ) : (fun _ _ => c : Readings (sourceAtlas symbols A) sign p) ∈ T := reads_const _ c
  refine closed_coefficient _ T scalar (fun i x hx => ?_) (openRules_symbol_mem symbols A sign p _
    (fun c => constantHom_mem_coefficient (scalar c)) fun j i im hj => raw (.symbol j i im) hj) (fun r => raw (.equation r) trivial) ?_ d
  · obtain ⟨K, old, h⟩ := hx
    exact ⟨K, old, h.wirt (Fin.natAdd n i)⟩
  · obtain ⟨K, old, h⟩ := jacobian_reads symbols A sign p clean
    exact ⟨K₀ ∪ K, (Finset.coe_union _ _).trans_subset (union_subset old₀ old), (h.restrict base).inv fun ρ x hx => hx⟩

/-- A re-expanded raw function is admissible over finitely many old raw functions, all of them at labels which are read.
Source: `04-calculus.tex:95–109,1018–1049,1086–1105`. -/
theorem series_reads (α : Space p.val) : ∃ K : Finset (Source m q × Space p.val), ↑K ⊆ oldLabels symbols A clean sign p ∧
    Reads (regularPoints symbols A sign p) K (seriesValue symbols A clean sign p α) := by
  classical
  obtain ⟨K₀, old₀, base⟩ := regular_open symbols A sign p clean
  exact (reads_closed symbols A sign p clean p.val).run _ 0 p.val (by simp) (rawArray_coefficient _ fun ν hν =>
    ⟨K₀ ∪ {(.main, prefixOf p ν)}, (Finset.coe_union _ _).trans_subset
      (union_subset old₀ (singleton_old symbols A sign p clean (s := .main) trivial hν)),
      (reads_value Source.main (prefixOf p ν)).restrict base⟩) 0

#print axioms series_reads

end Hilbert16.CleanRoom.Series
