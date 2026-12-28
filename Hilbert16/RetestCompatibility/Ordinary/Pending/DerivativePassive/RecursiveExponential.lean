import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.LastBackstep
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailItems
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedLastExp
/-! # A descending choice of background exponential tails -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.IndependentDerivatives
open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The later band supplies the control for precisely the product formed
at the preceding band. The last band has its own leaf estimates.
Source: 04-calculus.tex:315–354,356–402,407–429. The original finite formulas are retained on longer
backward intervals, 03-separation.tex:1380–1392 and 04-calculus.tex:46–77,315–354,356–402. -/
def retainedExpWithSources (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (l : Fin m) :
    { T : PacketTailCore C D p 0 (fun sign => liftedExp (C.background sign p l)) //
      T.KeepsOrders ∧ ∃ theta : PacketRequest m n k b → ℝ,
        (∀ R, 0 < theta R) ∧ TailFactorTransport T theta ∧ TailBackstepStable T } :=
  if hlast : p.val + 1 = m then
    ⟨expBackgroundLastTailCoreOf C D p hp0 hlast l,
      expBackgroundLastTailCoreOf_keepsOrders C D p hp0 hlast l,
      fun _ => (1 / 2 : ℝ), fun _ => by norm_num,
      expBackgroundLastTailCoreOf_factorTransport C D p hp0 hlast l,
      lastExp_backstep C D p hp0 hlast l⟩
  else
    have hp : p.val + 1 < m := by have := p.isLt; omega
    let T := retainedExpWithSources C D (nextBand p hp) (Nat.succ_pos _) l
    let next : CoefTail C D (nextBand p hp) 0 := ⟨_, T.val, T.property.1⟩
    let control := expBackgroundProductControl_of_source C D p hp l next T.property.2
    ⟨retainedExpStep C D p hp hp0 l next control rfl,
      retainedExpStep_keeps C D p hp hp0 l next control rfl,
      retainedExpStep_sources C D p hp hp0 l next T.property.2 rfl⟩
termination_by m - p.val

/-- The actual selected tail, with both derivative orders retained.
Source: 04-calculus.tex:315–354,356–385. -/
def retainedExpTail (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (l : Fin m) :
    { T : PacketTailCore C D p 0 (fun sign => liftedExp (C.background sign p l)) //
      T.KeepsOrders } :=
  ⟨(retainedExpWithSources C D p hp0 l).val, (retainedExpWithSources C D p hp0 l).property.1⟩

/-- Read the recursively retained tail as a coefficient. -/
def retainedExpCoef (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (l : Fin m) : CoefTail C D p 0 :=
  ⟨_, (retainedExpTail C D p hp0 l).val, (retainedExpTail C D p hp0 l).property⟩

theorem retainedExpCoef_fn (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (l : Fin m) :
    (retainedExpCoef C D p hp0 l).fn =
      fun sign => liftedExp (C.background sign p l) := rfl

/-- Each selected coefficient retains the source comparison of its own tail.
Source: 04-calculus.tex:356–402,407–429. -/
theorem retainedExpCoef_sources (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (l : Fin m) :
    CoefTailSourceControls (retainedExpCoef C D p hp0 l) :=
  (retainedExpWithSources C D p hp0 l).property.2

/-- The terminal coefficient has the prescribed leaf atlas.
Source: 04-calculus.tex:315–354,362–365. -/
theorem retainedExpCoef_last_atlas (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m) :
    (retainedExpCoef C D p hp0 l).tail.atlas =
      (retainedLastExpTail_exists C D p hp0 hlast l).choose.atlas := by
  change (retainedExpWithSources C D p hp0 l).val.atlas = _
  rw [retainedExpWithSources.eq_def, dif_pos hlast]
  exact retainedLastExp_atlas C D p hp0 hlast l

/-- At the last band the coefficient is the terminal exponential tail, whose demand reads only the items of its request, and
only their data before the ceiling. Source: 04-calculus.tex:141–158,315–354. -/
theorem retainedExpCoef_last_reads (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m) :
    (retainedExpCoef C D p hp0 l).tail.ReadsItems ∧ (retainedExpCoef C D p hp0 l).tail.ReadsBeforeCeiling := by
  change (retainedExpWithSources C D p hp0 l).val.ReadsItems ∧ (retainedExpWithSources C D p hp0 l).val.ReadsBeforeCeiling
  rw [retainedExpWithSources.eq_def, dif_pos hlast]
  exact ⟨expBackgroundLastTailCoreOf_readsItems C D p hp0 hlast l,
    expBackgroundLastTailCoreOf_readsBeforeCeiling C D p hp0 hlast l⟩

/-- At each earlier band the coefficient is the product built with the
source estimate of the next coefficient. Source: 04-calculus.tex:315–354,407–429. -/
theorem retainedExpCoef_step_tail (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (hp : p.val + 1 < m) (l : Fin m) :
    (retainedExpCoef C D p hp0 l).tail =
      retainedExpStep C D p hp hp0 l
        (retainedExpCoef C D (nextBand p hp) (Nat.succ_pos _) l)
        (expBackgroundProductControl_of_source C D p hp l _
          (retainedExpCoef_sources C D (nextBand p hp) (Nat.succ_pos _) l)) rfl := by
  have hn : ¬ p.val + 1 = m := by omega
  change (retainedExpWithSources C D p hp0 l).val = _
  rw [retainedExpWithSources.eq_def, dif_neg hn]
  <;> rfl

/-- At the last band the chosen exponential has the finite leaf formula. -/
theorem retainedExpCoef_last (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m)
    (sign : Bool) (ν : Retest.FlagExponent m) :
    ((retainedExpCoef C D p hp0 l).tail.atlas.tree.array sign).coeff ν =
      if ∀ q : Fin m, q ≠ p → exponentCoordinates m ν q = 0 then
        lastExpCoefficient C p l sign (exponentCoordinates m ν p) else 0 := by
  rw [retainedExpCoef_last_atlas C D p hp0 hlast l]
  exact (retainedLastExpTail_exists C D p hp0 hlast l).choose_spec.2.2 sign ν

/-- At an earlier band the chosen exponential retains the exact product and
power-sum recipe from the recursively chosen next band. -/
theorem retainedExpCoef_step (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (hp : p.val + 1 < m) (l : Fin m)
    (sign : Bool) (ν : Retest.FlagExponent m) :
    ((retainedExpCoef C D p hp0 l).tail.atlas.tree.array sign).coeff ν =
      if ∀ (q : Fin m) (_ : q.val < p.val), exponentCoordinates m ν q = 0 then
        ((((retainedExpSeries C D p hp l
          (retainedExpCoef C D (nextBand p hp) (Nat.succ_pos _) l)
          (expBackgroundProductControl_of_source C D p hp l _
            (retainedExpCoef_sources C D (nextBand p hp) (Nat.succ_pos _) l))).coef
          (exponentCoordinates m ν p)).tail.atlas.tree.array sign).coeff ν)
      else 0 := by
  rw [retainedExpCoef_step_tail C D p hp0 hp l]
  exact retainedExpStep_array C D p hp hp0 l _
    (expBackgroundProductControl_of_source C D p hp l _
      (retainedExpCoef_sources C D (nextBand p hp) (Nat.succ_pos _) l)) rfl sign ν

/-- Every retained exponential coefficient reads only the items of its requests, and only their data before the ceiling.
Source: 04-calculus.tex:141–158,315–354. -/
theorem retainedExpCoef_reads (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (l : Fin m) :
    (retainedExpCoef C D p hp0 l).tail.ReadsItems ∧ (retainedExpCoef C D p hp0 l).tail.ReadsBeforeCeiling := by
  by_cases hlast : p.val + 1 = m
  · exact retainedExpCoef_last_reads C D p hp0 hlast l
  · have hp : p.val + 1 < m := by have := p.isLt; omega
    have ih := retainedExpCoef_reads C D (nextBand p hp) (Nat.succ_pos _) l
    rw [retainedExpCoef_step_tail C D p hp0 hp l]
    exact retainedExpStep_reads C D p hp hp0 l _ _ rfl ih.1 ih.2
termination_by m - p.val

/-- At the last band the coefficient is the terminal exponential tail, whose demand names only the domains of its request.
Source: 04-calculus.tex:141–158,315–354. -/
theorem retainedExpCoef_last_keepsNamed (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m) :
    (retainedExpCoef C D p hp0 l).tail.KeepsNamed := by
  change (retainedExpWithSources C D p hp0 l).val.KeepsNamed
  rw [retainedExpWithSources.eq_def, dif_pos hlast]
  exact expBackgroundLastTailCoreOf_keepsNamed C D p hp0 hlast l

/-- Every retained exponential coefficient names only the domains of its requests. Source: 04-calculus.tex:141–158,315–354. -/
theorem retainedExpCoef_keepsNamed (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (l : Fin m) : (retainedExpCoef C D p hp0 l).tail.KeepsNamed := by
  by_cases hlast : p.val + 1 = m
  · exact retainedExpCoef_last_keepsNamed C D p hp0 hlast l
  · have hp : p.val + 1 < m := by have := p.isLt; omega
    have ih := retainedExpCoef_keepsNamed C D (nextBand p hp) (Nat.succ_pos _) l
    rw [retainedExpCoef_step_tail C D p hp0 hp l]
    exact retainedExpStep_keepsNamed C D p hp hp0 l _ _ rfl ih
termination_by m - p.val

end Hilbert16.RetestCompatibility.DerivativePassive
