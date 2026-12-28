import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
/-!
# Constant lifted functions and products

Source: 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type}

/-- A globally defined constant function, with a representative at every lift. -/
def liftedConstant (Tag : Type) (d : ℕ) (c : ℂ) : LiftedFunction Tag d where
  Representative := Tag
  tag := id
  domain := fun _ => Set.univ
  domain_open := fun _ => isOpen_univ
  value := fun _ _ => c
  smooth := fun _ => contDiffOn_const
  overlap := fun _ _ _ _ _ => rfl

/-- The product of two lifted functions on common lifts. -/
def liftedMul {d : ℕ} (f g : LiftedFunction Tag d) : LiftedFunction Tag d where
  Representative := AddRep f g
  tag := fun r => r.lift
  domain := fun r => f.domain r.repF ∩ g.domain r.repG
  domain_open := fun r => (f.domain_open r.repF).inter (g.domain_open r.repG)
  value := fun r y => f.value r.repF y * g.value r.repG y
  smooth := fun r => ((f.smooth r.repF).mono Set.inter_subset_left).mul
    ((g.smooth r.repG).mono Set.inter_subset_right)
  overlap := by
    intro r s htag y hy
    have hf : f.tag r.repF = f.tag s.repF := by rw [r.coherentF, s.coherentF, htag]
    have hg : g.tag r.repG = g.tag s.repG := by rw [r.coherentG, s.coherentG, htag]
    show f.value r.repF y * g.value r.repG y = f.value s.repF y * g.value s.repG y
    rw [f.overlap _ _ hf ⟨hy.1.1, hy.2.1⟩, g.overlap _ _ hg ⟨hy.1.2, hy.2.2⟩]

/-- The exponential of a lifted function, on its representatives. -/
def liftedExp {d : ℕ} (f : LiftedFunction Tag d) : LiftedFunction Tag d where
  Representative := f.Representative
  tag := f.tag
  domain := f.domain
  domain_open := f.domain_open
  value := fun r y => Complex.exp (f.value r y)
  smooth := fun r => (f.smooth r).cexp
  overlap := fun r s h y hy => congrArg Complex.exp (f.overlap r s h hy)

end Hilbert16.OwningSymbols
