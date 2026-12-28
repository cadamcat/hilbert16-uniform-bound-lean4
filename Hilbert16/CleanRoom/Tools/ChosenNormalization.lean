import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.OrdinaryReciprocal
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Shift
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Unit
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Identifying the first exponent after a prescribed normalization -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- At the sum of two lower exponent bounds only the two boundary
coefficients contribute. No coefficient at a smaller exponent survives. -/
theorem sum_orders {m : ℕ} {R : Type} [CommRing R]
    (a b : HahnSeries (Retest.FlagExponent m) R) (ν ξ : Retest.FlagExponent m)
    (left : ∀ μ, μ < ν → a.coeff μ = 0)
    (right : ∀ μ, μ < ξ → b.coeff μ = 0) :
    (∀ μ, μ < ν+ξ → (a*b).coeff μ = 0) ∧
      (a*b).coeff (ν+ξ) = a.coeff ν * b.coeff ξ := by
  classical
  have bound (p : Retest.FlagExponent m × Retest.FlagExponent m)
      (hp : p.1 ∈ a.support) (hq : p.2 ∈ b.support) : ν ≤ p.1 ∧ ξ ≤ p.2 :=
    ⟨le_of_not_gt fun h => (HahnSeries.mem_support _ _).mp hp (left _ h),
      le_of_not_gt fun h => (HahnSeries.mem_support _ _).mp hq (right _ h)⟩
  constructor
  · intro μ hμ
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hu,hv,eq⟩ := Finset.mem_antidiagonal.mp hp
    have H := bound p hu hv
    have ge := add_le_add H.1 H.2
    rw [eq] at ge
    exact (hμ.not_ge ge).elim
  · rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_single (ν,ξ)
    · intro p hp diff
      obtain ⟨hu,hv,eq⟩ := Finset.mem_antidiagonal.mp hp
      have h := bound p hu hv
      have first : p.1 = ν := by
        apply le_antisymm _ h.1
        exact (add_le_add_iff_right ξ).mp (by
          rw [← eq]
          exact add_le_add_right h.2 _)
      have second : p.2 = ξ := by
        rw [first] at eq
        exact add_left_cancel eq
      exact (diff (Prod.ext first second)).elim
    · intro absent
      by_cases ha : a.coeff ν = 0
      · simp [ha]
      have hb : b.coeff ξ = 0 := by
        by_contra hb
        exact absent (Finset.mem_antidiagonal.mpr
          ⟨(HahnSeries.mem_support _ _).mpr ha,(HahnSeries.mem_support _ _).mpr hb,rfl⟩)
      simp [hb]

namespace PacketFormula

open private operation_done from Hilbert16.CleanRoom.PacketFormula
open private order_of_monomial_on from Hilbert16.CleanRoom.Shift

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Dividing by a prescribed monomial subtracts its exponent from
the first order of the actual stored packet. -/
theorem chosen_shift (Y : Fin (d+1) → RealPacketField Tag F n b)
    (B : PacketRegimeWitness (Y 0).core) (i : Fin (d+1))
    (ν : Retest.FlagExponent m) (first : FirstPairedExponent (Y i).core ν)
    (γ : Space m) {Q : RealPacketField Tag F n b}
    (h : interpret Y B (.mul (.base i) (.monomial (-γ))) = some Q) :
    (∀ sign μ, μ < ν-exponentOfCoordinates m γ → (Q.core.tree.array sign).coeff μ = 0) ∧
      ∀ sign, (Q.core.tree.array sign).coeff (ν-exponentOfCoordinates m γ) =
        ((Y i).core.tree.array sign).coeff ν := by
  let S := CurrentState.initial Y B
  obtain ⟨out, receipt, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [interpretOn] at receipt
  obtain ⟨X,hX,next⟩ := from_bind receipt
  have base : some (S.lookup i) = some X := hX
  cases Option.some.inj base
  obtain ⟨Z,hZ,finish⟩ := from_bind next
  obtain ⟨out',hQ,eq⟩ := from_bind finish
  cases Option.some.inj eq
  obtain ⟨K',done,rfl,_⟩ := operation_done hQ
  let result := (Z.change.next.append K' done).result Z.change.next
  change (∀ sign μ, μ < ν-exponentOfCoordinates m γ → (result.core.tree.array sign).coeff μ = 0) ∧
    ∀ sign, (result.core.tree.array sign).coeff (ν-exponentOfCoordinates m γ) = ((Y i).core.tree.array sign).coeff ν
  rw [show result = done.field from CurrentState.append_result _ _ _]
  have each (sign : Bool) := order_of_monomial_on Y _ hZ sign
  simp only [negate_order] at each
  have calculation (sign : Bool) := Calculation.binary.formal done.2.2.2.2 sign
  have actual (sign : Bool) : (K'.tree.array sign).toHahnSeries =
      ((Y i).core.tree.array sign).toHahnSeries * ((Z.result _).core.tree.array sign).toHahnSeries := by
    have read := calculation sign
    change (K'.tree.array sign).toHahnSeries =
      ((Z.change.next.cores (Z.change.keep (S.lookup i).slot)).tree.array sign).toHahnSeries *
        ((Z.change.next.cores Z.slot).tree.array sign).toHahnSeries at read
    have old := CurrentState.Change.kept_tree _ Z.change (S.lookup i).slot
    change (Z.change.next.cores (Z.change.keep (S.lookup i).slot)).tree = (Y i).core.tree at old
    rwa [old] at read
  have bound (sign : Bool) := sum_orders ((Y i).core.tree.array sign).toHahnSeries
    ((Z.result _).core.tree.array sign).toHahnSeries ν (-(exponentOfCoordinates m γ)) (first.2 sign) (each sign).1
  constructor
  · intro sign μ below
    change (K'.tree.array sign).toHahnSeries.coeff μ = 0
    rw [actual sign]
    exact (bound sign).1 μ (by simpa only [sub_eq_add_neg] using below)
  · intro sign
    change (K'.tree.array sign).toHahnSeries.coeff _ = _
    rw [actual sign,sub_eq_add_neg,(bound sign).2]
    change ((Y i).core.tree.array sign).coeff ν * ((Z.result _).core.tree.array sign).coeff
      (-exponentOfCoordinates m γ) = _
    rw [(each sign).2,mul_one]

end PacketFormula

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Endpoint

/-- When the computed quotient is positive and its exponent-zero
germ survives, the prescribed monomial is the first monomial.
The germ may vanish at the limiting ordinary point. -/
theorem first_of_chosen_normalization (E : Endpoint source) (i : Fin (E.d+1))
    (nz : ¬ (E.slots i).core.tree.array.IsZero) (γ : Space E.m)
    (f : PacketFormula (E.d+1) E.n E.m E.k)
    (eq : f = .mul (.base i) (.monomial (-γ)))
    (ok : (E.history.packet f).isSome)
    (pos : ((E.history.packet f).get ok).Positive)
    (survives : ∃ sign, (((E.history.packet f).get ok).core.tree.array sign).coeff 0 ≠ 0) :
    E.firstExponent i nz = exponentOfCoordinates E.m γ := by
  subst f
  let Q := (E.history.packet (.mul (.base i) (.monomial (-γ)))).get ok
  let ν := E.firstExponent i nz
  have first : FirstPairedExponent (E.slots i).core ν := (first_paired_exponent _ nz).choose_spec
  have formal := PacketFormula.chosen_shift E.slots E.anchors i ν first γ (Option.some_get ok).symm
  apply le_antisymm
  · by_contra! h
    obtain ⟨sign,nonzero⟩ := survives
    exact nonzero (formal.1 sign 0 (sub_pos.mpr h))
  · by_contra! h
    obtain ⟨sign,nonzero⟩ := first.1
    exact nonzero ((formal.2 sign).symm.trans (pos sign _ (sub_neg.mpr h)))

/-- The positivity of a prescribed quotient is a formal property,
so a new regime on the same fields only needs its nonzero limit. -/
theorem unit_of_positive_chosen_normalization (E : Endpoint source)
    (calculus : Packages.FormulaPacketClosure source) (i : Fin (E.d+1))
    (nz : ¬ (E.slots i).core.tree.array.IsZero) (γ : Space E.m)
    (f : PacketFormula (E.d+1) E.n E.m E.k)
    (eq : f = .mul (.base i) (.monomial (-γ)))
    (ok : (E.history.packet f).isSome)
    (pos : ((E.history.packet f).get ok).Positive)
    {c : ℝ} (nonzero : c ≠ 0)
    (lim : Tendsto (E.history.value f ∘ E.anchors.point) atTop (𝓝 c)) :
    E.firstExponent i nz = exponentOfCoordinates E.m γ ∧ E.UnitAt i := by
  have adm : Stage.wellFormed E.slots E.anchors f := by
    subst f
    exact ⟨trivial,trivial⟩
  obtain ⟨ok',result,pay⟩ := (calculus.1 E).1 f adm
  obtain ⟨_,⟨L⟩⟩ := pay pos
  let Q := (E.history.packet f).get ok
  have limQ : Tendsto (fun a => (Q.value (E.anchors.point a) : ℂ)) atTop (𝓝 (c : ℂ)) := by
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp lim).congr' ?_
    filter_upwards [PacketFormula.result_tail E.slots E.anchors result] with a ha
    exact congrArg Complex.ofReal (result.2.2.1 ha).symm
  have reads (sign : Bool) : Germ.value ((Q.core.tree.array sign).coeff 0 :
      Germ (𝓝 E.b) ℂ) = (c : ℂ) :=
    tendsto_nhds_unique (limit_at_anchors (P := E.field) (A := E.anchors) result.1 L sign) limQ
  have coeff (sign : Bool) : (Q.core.tree.array sign).coeff 0 ≠ 0 := by
    intro h
    have read := reads sign
    rw [h] at read
    exact nonzero (Complex.ofReal_eq_zero.mp read.symm)
  have first := E.first_of_chosen_normalization i nz γ f eq ok pos ⟨true,coeff true⟩
  refine ⟨first,E.unit_of_first i calculus nz ?_⟩
  intro sign
  have formal := PacketFormula.chosen_shift E.slots E.anchors i (E.firstExponent i nz)
    (first_paired_exponent _ nz).choose_spec γ (by
      have read := (Option.some_get ok).symm
      change f.interpret E.slots E.anchors = some Q at read
      rwa [eq] at read)
  rw [first,sub_self] at formal
  rw [first,← formal.2 sign,reads sign]
  exact Complex.ofReal_ne_zero.mpr nonzero

/-- A uniformly bounded prescribed quotient with a nonzero numerical
limit determines both the first exponent and the numerical unit. -/
theorem unit_of_chosen_normalization (E : Endpoint source)
    (calculus : Packages.FormulaPacketClosure source) (i : Fin (E.d+1))
    (nz : ¬ (E.slots i).core.tree.array.IsZero) (γ : Space E.m)
    (f : PacketFormula (E.d+1) E.n E.m E.k)
    (eq : f = .mul (.base i) (.monomial (-γ)))
    (bounded : PacketFormula.BoundedNear E.anchors.point E.b (E.history.value f))
    {c : ℝ} (nonzero : c ≠ 0)
    (lim : Tendsto (E.history.value f ∘ E.anchors.point) atTop (𝓝 c)) :
    E.firstExponent i nz = exponentOfCoordinates E.m γ ∧ E.UnitAt i := by
  have adm : Stage.wellFormed E.slots E.anchors f := by
    subst f
    exact ⟨trivial,trivial⟩
  obtain ⟨ok,result,_⟩ := (calculus.1 E).1 f adm
  exact E.unit_of_positive_chosen_normalization calculus i nz γ f eq ok
    (result.2.2.2 bounded) nonzero lim

end Endpoint

#print axioms sum_orders
#print axioms PacketFormula.chosen_shift
#print axioms Endpoint.first_of_chosen_normalization
#print axioms Endpoint.unit_of_positive_chosen_normalization
#print axioms Endpoint.unit_of_chosen_normalization

end Hilbert16.CleanRoom
