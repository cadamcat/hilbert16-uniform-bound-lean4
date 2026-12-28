import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
import Hilbert16.OwningSymbols.TailItems
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Retaining the coefficients of a final-band background exponential -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

open private LeafSeries.coef LeafCoef.germ lastExpAtlas lastExpSeries
  from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The finite exponential coefficient assembled from final-band background germs. -/
def lastExpCoefficient (C : PacketCore Tag F n b) (p l : Fin m) (sign : Bool) (a : ℝ) :
    ComplexOrdinaryGerm b := LeafCoef.germ (LeafSeries.coef (lastExpSeries C p l sign) a)

/-- The demand of the terminal exponential tail reads only the items of its request: it adds the two roots, the uses and the
deeper transitions read from the labels, uses and transitions, and cuts the ordinary room to a radius read from the same.
Source: 04-calculus.tex:141–158,315–354. -/
theorem expBackgroundLastTailCoreOf_readsItems (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m) :
    (expBackgroundLastTailCoreOf C D p hp0 hlast l).ReadsItems := by
  rintro R R' _ _ ⟨h1, h2, h3, h4, h5, h6, h7⟩
  cases R
  cases R'
  dsimp only at h1 h2 h3 h4 h5 h6 h7
  subst h1 h2 h3 h4 h5 h6 h7
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The demand of the terminal exponential tail reads only the data of its request fixed before the ceiling of the angles.
Source: 04-calculus.tex:141–158,315–354. -/
theorem expBackgroundLastTailCoreOf_readsBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m) :
    (expBackgroundLastTailCoreOf C D p hp0 hlast l).ReadsBeforeCeiling := by
  rintro R R' _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  cases R
  cases R'
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Use the terminal exponential atlas, including its raw functions and the last coefficient series; its demand reads only the
items of its request, and only their data before the ceiling. Source: 04-calculus.tex:141–158,315–354,362–365. -/
theorem retainedLastExpTail_exists_items (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m) :
    ∃ T : PacketTailCore C D p 0 (fun sign => liftedExp (C.background sign p l)),
      (T.KeepsOrders ∧ T.atlas = lastExpAtlas C p hp0 hlast l ∧
        ∀ sign ν, (T.atlas.tree.array sign).coeff ν =
          if ∀ q : Fin m, q ≠ p → exponentCoordinates m ν q = 0 then
            lastExpCoefficient C p l sign (exponentCoordinates m ν p) else 0) ∧
      T.ReadsItems ∧ T.ReadsBeforeCeiling := by
  exact ⟨expBackgroundLastTailCoreOf C D p hp0 hlast l,
    ⟨expBackgroundLastTailCoreOf_keepsOrders C D p hp0 hlast l, rfl, fun _ _ => rfl⟩,
    expBackgroundLastTailCoreOf_readsItems C D p hp0 hlast l,
    expBackgroundLastTailCoreOf_readsBeforeCeiling C D p hp0 hlast l⟩

/-- Use the terminal exponential atlas, including its raw functions and
the last coefficient series. Source: 04-calculus.tex:315–354,362–365. -/
theorem retainedLastExpTail_exists (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m) :
    ∃ T : PacketTailCore C D p 0 (fun sign => liftedExp (C.background sign p l)),
      T.KeepsOrders ∧ T.atlas = lastExpAtlas C p hp0 hlast l ∧
      ∀ sign ν, (T.atlas.tree.array sign).coeff ν =
        if ∀ q : Fin m, q ≠ p → exponentCoordinates m ν q = 0 then
          lastExpCoefficient C p l sign (exponentCoordinates m ν p) else 0 := by
  obtain ⟨T, h, _⟩ := retainedLastExpTail_exists_items C D p hp0 hlast l
  exact ⟨T, h⟩

/-- The selected terminal exponential has the same formal atlas as the
original coefficient specification. Source: 04-calculus.tex:315–354,362–365. -/
theorem retainedLastExp_atlas (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m) :
    (expBackgroundLastTailCoreOf C D p hp0 hlast l).atlas =
      (retainedLastExpTail_exists C D p hp0 hlast l).choose.atlas :=
  (retainedLastExpTail_exists C D p hp0 hlast l).choose_spec.2.1.symm

#print axioms expBackgroundLastTailCoreOf_readsItems
#print axioms expBackgroundLastTailCoreOf_readsBeforeCeiling
#print axioms retainedLastExpTail_exists_items

/-- The demand of the terminal exponential tail names only the domains of its request. Source: 04-calculus.tex:141–158,315–354. -/
theorem expBackgroundLastTailCoreOf_keepsNamed (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m) :
    (expBackgroundLastTailCoreOf C D p hp0 hlast l).KeepsNamed := by
  intro R _ U hU
  cases R
  exact hU

end Hilbert16.RetestCompatibility.DerivativePassive
