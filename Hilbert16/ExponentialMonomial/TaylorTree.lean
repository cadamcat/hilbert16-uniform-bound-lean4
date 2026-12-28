import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.TreeSupportFinite
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# The Taylor tree of an exponential monomial

The leaf coefficient at an exponent is the ordinary germ of its full-length
Taylor terms: products of background-atlas leaf coefficients and exponentials
of terminal backgrounds. The children are the formally nonvanishing exponents.
Source: 04-calculus.tex:245–277,337–354.
-/

noncomputable section

open Classical
open scoped Topology

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Filter

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The common ordinary room of the atlas coefficients used by full-length terms. -/
def leafDomain (C : PacketCore Tag F n b) (sign : Bool) (terms : List (TaylorTerm m m)) :
    Set (ComplexSpace n) :=
  (⋂ f ∈ termFactors terms, ((C.backgroundAtlas f.1).coefficient sign f.2).domain) ∩
    ⋂ l, ((C.backgroundAtlas l).coefficient sign 0).domain

theorem leafDomain_open (C : PacketCore Tag F n b) (sign : Bool)
    (terms : List (TaylorTerm m m)) : IsOpen (leafDomain C sign terms) :=
  (isOpen_biInter_finset fun f _ => ((C.backgroundAtlas f.1).coefficient sign f.2).domain_open).inter
    (isOpen_iInter_of_finite fun l => ((C.backgroundAtlas l).coefficient sign 0).domain_open)

theorem contains_leafDomain (C : PacketCore Tag F n b) (sign : Bool)
    (terms : List (TaylorTerm m m)) : (fun j => (b j : ℂ)) ∈ leafDomain C sign terms :=
  ⟨Set.mem_iInter₂.mpr fun f _ => ((C.backgroundAtlas f.1).coefficient sign f.2).contains_germ,
    Set.mem_iInter.mpr fun l => ((C.backgroundAtlas l).coefficient sign 0).contains_germ⟩

/-- The value of one full-length term on ordinary inputs. -/
def leafTermValue (C : PacketCore Tag F n b) (sign : Bool) (τ : TaylorTerm m m)
    (z : ComplexSpace n) : ℂ :=
  τ.coeff * (τ.factors.map fun f => ((C.backgroundAtlas f.1).coefficient sign f.2).value z).prod *
    Complex.exp (∑ l, (τ.background l : ℂ) * ((C.backgroundAtlas l).coefficient sign 0).value z)

/-- The finite sum of the full-length terms on ordinary inputs. -/
def leafValue (C : PacketCore Tag F n b) (sign : Bool) (terms : List (TaylorTerm m m))
    (z : ComplexSpace n) : ℂ :=
  (terms.map fun τ => leafTermValue C sign τ z).sum

theorem leafValue_analytic (C : PacketCore Tag F n b) (sign : Bool)
    (terms : List (TaylorTerm m m)) :
    AnalyticOnNhd ℂ (leafValue C sign terms) (leafDomain C sign terms) := by
  have hfac : ∀ f ∈ termFactors terms, AnalyticOnNhd ℂ
      ((C.backgroundAtlas f.1).coefficient sign f.2).value (leafDomain C sign terms) :=
    fun f hf => ((C.backgroundAtlas f.1).coefficient sign f.2).analytic.mono
      fun z hz => Set.mem_iInter₂.mp hz.1 f hf
  have hzero : ∀ l, AnalyticOnNhd ℂ ((C.backgroundAtlas l).coefficient sign 0).value
      (leafDomain C sign terms) :=
    fun l => ((C.backgroundAtlas l).coefficient sign 0).analytic.mono
      fun z hz => Set.mem_iInter.mp hz.2 l
  have hterm : ∀ τ ∈ terms, AnalyticOnNhd ℂ (leafTermValue C sign τ) (leafDomain C sign terms) := by
    intro τ hτ z hz
    have hprod : ∀ L : List (Fin m × Space m), (∀ f ∈ L, f ∈ τ.factors) →
        AnalyticAt ℂ (fun z => (L.map fun f =>
          ((C.backgroundAtlas f.1).coefficient sign f.2).value z).prod) z := by
      intro L hL
      induction L with
      | nil => simpa using analyticAt_const
      | cons f L ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (hfac f (mem_termFactors hτ (hL f List.mem_cons_self)) z hz).mul
          (ih fun g hg => hL g (List.mem_cons_of_mem _ hg))
    refine (analyticAt_const.mul (hprod τ.factors fun _ h => h)).mul ?_
    exact (Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul (hzero l z hz)).cexp
  intro z hz
  have h : ∀ L : List (TaylorTerm m m), (∀ τ ∈ L, τ ∈ terms) →
      AnalyticAt ℂ (fun z => (L.map fun τ => leafTermValue C sign τ z).sum) z := by
    intro L hL
    induction L with
    | nil => simpa using analyticAt_const
    | cons τ L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hterm τ (hL τ List.mem_cons_self) z hz).add
        (ih fun σ hσ => hL σ (List.mem_cons_of_mem _ hσ))
  exact h terms fun _ h => h

/-- The ordinary germ of a list of full-length terms. -/
def leafGerm (C : PacketCore Tag F n b) (sign : Bool) (terms : List (TaylorTerm m m)) :
    ComplexOrdinaryGerm b :=
  ComplexOrdinaryGerm.ofFun (fun t : Space n => leafValue C sign terms (fun j => (t j : ℂ)))
    (by
      have hcoe : AnalyticAt ℝ (fun t : Space n => (fun j => ((t j : ℝ) : ℂ))) b :=
        AnalyticAt.pi fun j =>
          (Complex.ofRealCLM.analyticAt _).comp
            ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt _)
      have h1 : AnalyticAt ℝ (leafValue C sign terms) (fun j => (b j : ℂ)) :=
        (leafValue_analytic C sign terms _ (contains_leafDomain C sign terms)).restrictScalars
      show AnalyticAt ℝ ((leafValue C sign terms) ∘ (fun t : Space n => (fun j => ((t j : ℝ) : ℂ)))) b
      exact h1.comp hcoe)

/-- Its actual holomorphic representative. -/
def leafOrdinary (C : PacketCore Tag F n b) (sign : Bool) (terms : List (TaylorTerm m m)) :
    OrdinaryCoefficient n b (leafGerm C sign terms) where
  domain := leafDomain C sign terms
  domain_open := leafDomain_open C sign terms
  contains_germ := contains_leafDomain C sign terms
  value := leafValue C sign terms
  analytic := leafValue_analytic C sign terms
  coefficient_germ := rfl

theorem leafGerm_nil (C : PacketCore Tag F n b) (sign : Bool) :
    leafGerm C sign ([] : List (TaylorTerm m m)) = 0 := rfl

/-- The full-length terms at a leaf. -/
abbrev leafTerms (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) (ν : Space m) :
    List (TaylorTerm m m) :=
  labelTerms C γ sign m le_rfl ν

/-- Admitted leaves: every coordinate is a child of its own prefix. -/
def AdmittedLeaf (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) (ν : Space m) : Prop :=
  ∀ j : Fin m, ν j ∈ taylorChildren C γ sign j (PacketLabel.takePrefix ν j)

theorem leafTerms_nil_of_not_child (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool)
    (ν : Space m) (j : Fin m)
    (hj : ν j ∉ taylorChildren C γ sign j (PacketLabel.takePrefix ν j)) :
    leafTerms C γ sign ν = [] := by
  have hnil : labelTerms C γ sign (j.val + 1) j.isLt (prefixOf ν (j.val + 1) j.isLt) = [] := by
    by_contra h
    exact hj h
  exact labelTerms_prefix_nil C γ sign ν (j.val + 1) j.isLt hnil m le_rfl j.isLt

theorem admitted_of_leafGerm_ne_zero (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool)
    (ν : Space m) (h : leafGerm C sign (leafTerms C γ sign ν) ≠ 0) : AdmittedLeaf C γ sign ν := by
  intro j
  by_contra hj
  rw [leafTerms_nil_of_not_child C γ sign ν j hj, leafGerm_nil] at h
  exact h rfl

/-- The coefficient array of one sign. -/
def taylorArray (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) :
    Retest.CoefficientArray m (ComplexOrdinaryGerm b) where
  coeff ε := leafGerm C sign (leafTerms C γ sign (exponentCoordinates m ε))
  prefixLeftFinite := by
    refine Retest.PrefixLeftFinite.mono
      (prefixLeftFinite_of_children (taylorChildren C γ sign)
        (taylorChildren_left_finite C γ sign) {ν | AdmittedLeaf C γ sign ν} fun ν hν => hν) ?_
    intro ε hε
    exact ⟨exponentCoordinates m ε, admitted_of_leafGerm_ne_zero C γ sign _ hε,
      exponentOfCoordinates_coordinates m ε⟩

/-- The Taylor tree of `exp (-∑ γ_l Z_l)`.
Source: 04-calculus.tex:337–354. -/
def taylorTree (C : PacketCore Tag F n b) (γ : Space m) : PacketTree m n b where
  children := taylorChildren C γ
  children_left_finite := taylorChildren_left_finite C γ
  array := taylorArray C γ
  absent_leaf := by
    intro sign ν j hj
    change leafGerm C sign (leafTerms C γ sign (exponentCoordinates m (exponentOfCoordinates m ν))) = 0
    rw [exponentCoordinates_ofCoordinates, leafTerms_nil_of_not_child C γ sign ν j hj]
    rfl

#print axioms taylorTree

end Hilbert16.ExponentialMonomial
