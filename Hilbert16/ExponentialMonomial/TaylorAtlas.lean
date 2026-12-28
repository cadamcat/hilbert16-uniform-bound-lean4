import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.TailScaleIndependence
/-!
# Atlas properties of the Taylor raws

Taylor raws are independent of discarded free coordinates: their background
factors, current backgrounds and retained later scales are. A child outside
the Taylor tree has no terms, hence a zero raw function, and the on-path
exponent is always a child of an on-path prefix.
Source: 04-calculus.tex:95–100,337–354.
-/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Taylor raws at band `band` do not depend on free coordinates of earlier nodes. -/
theorem taylorLifted_independent (C : PacketCore Tag F n b) (sign : Bool) (band : Fin m)
    (terms : List (TaylorTerm m band.val)) :
    (taylorLifted C sign band terms).IndependentBefore (fun l => (F.freeNode l).val) band.val := by
  intro R x y hx hy hord hfree
  have hRx := (R.mem_domain x).mp hx
  have hRy := (R.mem_domain y).mp hy
  have hfac : ∀ f, R.factorValue x f = R.factorValue y f := fun f =>
    (C.backgroundAtlas f.1.1).raw_independent sign ⟨band.castSucc, f.1.2⟩ (R.factor f) x y
      (hRx.2 f) (hRy.2 f) hord hfree
  have hbg : ∀ l, (C.background sign band l).value (R.room.background l) x =
      (C.background sign band l).value (R.room.background l) y := fun l =>
    C.background_independent sign band l (R.room.background l) x y
      (((R.room.mem_domain x).mp hRx.1).2 l) (((R.room.mem_domain y).mp hRy.1).2 l) hord hfree
  have hrate : ∀ τ : TaylorTerm m band.val,
      (∑ l ∈ Finset.univ.filter (band ≤ ·), (τ.rate l : ℂ) *
        Complex.exp ((C.logarithm sign band l).value (R.room.logarithm l) x)) =
      ∑ l ∈ Finset.univ.filter (band ≤ ·), (τ.rate l : ℂ) *
        Complex.exp ((C.logarithm sign band l).value (R.room.logarithm l) y) := fun τ =>
    Finset.sum_congr rfl fun l hl => by
      rw [R.room.tail_scales_independent x y hRx.1 hRy.1 hord hfree l (Finset.mem_filter.mp hl).2]
  change R.value x = R.value y
  unfold TaylorRoom.value TaylorRoom.termValue
  simp only [hfac, hbg, hrate]

/-- The on-path exponent is a child of an on-path prefix. -/
theorem onPath_mem_taylorChildren (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool)
    (j : Fin m) : γ j ∈ taylorChildren C γ sign j (PacketLabel.takePrefix γ j) := by
  have hterms : prefixTerms C γ sign j (PacketLabel.takePrefix γ j) = [mainTerm γ j.val] :=
    labelTerms_onPath C γ sign j.val j.isLt.le
  change childTermsAt C γ sign j (PacketLabel.takePrefix γ j) (γ j) ≠ []
  unfold childTermsAt
  rw [hterms, BandExpansion.childTerms_main F j.isLt γ]
  exact List.cons_ne_nil _ _

/-- A child outside the Taylor tree has no terms. -/
theorem labelTerms_absent (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) (j : Fin m)
    (α : Space j.val) {a : ℝ} (ha : a ∉ taylorChildren C γ sign j α) :
    labelTerms C γ sign (j.val + 1) j.isLt (Fin.snoc α a) = [] := by
  rw [labelTerms_succ, Fin.init_snoc, Fin.snoc_last]
  by_contra h
  exact ha h

#print axioms taylorLifted_independent
#print axioms onPath_mem_taylorChildren

end Hilbert16.ExponentialMonomial
