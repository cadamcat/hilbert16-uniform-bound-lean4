import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.StructuralList
/-! # Limiting germs with the fresh transverse coordinate first

After the thickness equation the new ordinary coordinate has
a fixed base value. The limiting germ of each replayed operand
is the pullback of its old germ by deletion of that coordinate.
The operation applies to both determinations in the original order.
Source: `05-elimination.tex:319–332,408–418,474–493,970–978`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n l s : ℕ} {b : Space n} {c : Space l}

/-- Pull an ordinary germ back through the retained variables. -/
def alongInputs (σ : Fin n → Fin l) (base : ∀ i, c (σ i) = b i) :
    ComplexOrdinaryGerm b →+* ComplexOrdinaryGerm c :=
  ComplexOrdinaryGerm.pullback (fun x => x ∘ σ)
    (analyticAt_pi_iff.mpr fun i => (ContinuousLinearMap.proj (σ i) : Space l →L[ℝ] ℝ).analyticAt c)
    (funext base)

theorem alongInputs.real (σ : Fin n → Fin l) (base : ∀ i, c (σ i) = b i)
    {f : Space n → ℝ} {g : Space l → ℝ} (hf : AnalyticAt ℝ f b) (hg : AnalyticAt ℝ g c)
    (same : g =ᶠ[𝓝 c] fun t => f (t ∘ σ)) :
    realCoefficientGerm g hg = alongInputs σ base (realCoefficientGerm f hf) := by
  apply Subtype.ext
  change ((fun t : Space l => (g t : ℂ)) : Germ (𝓝 c) ℂ) =
    ((fun t : Space l => (f (t ∘ σ) : ℂ)) : Germ (𝓝 c) ℂ)
  apply Germ.coe_eq.mpr
  exact same.mono fun _ eq => congrArg Complex.ofReal eq

def frontInputs (u : ℝ) (b : Space n) :
    ComplexOrdinaryGerm b →+* ComplexOrdinaryGerm (Fin.cons u b : Space (n + 1)) :=
  alongInputs Fin.succ (fun _ => Fin.cons_succ _ _ _)

def GermTuple.front (u : ℝ) (a : GermTuple) : GermTuple :=
  ⟨a.n + 1, Fin.cons u a.b, a.count, fun i sign => frontInputs u a.b (a.germs i sign)⟩

def AnalyticProfile.front (u : ℝ) (a : AnalyticProfile) : AnalyticProfile :=
  ⟨a.n + 1, Fin.cons u a.b, a.arity, fun i sign => frontInputs u a.b (a.germs i sign)⟩

/-- Identify the tuple when the retained embedding lands in the last
positions and the fresh value is the first coordinate of the base. -/
theorem front_tuples (u : ℝ) (σ : Fin n → Fin l) (base : ∀ i, c (σ i) = b i)
    (size : l = n + 1) (keep : ∀ i, (σ i).val = 1 + i.val)
    (first : ∃ j : Fin l, j.val = 0 ∧ c j = u)
    {f : Fin s → Bool → ComplexOrdinaryGerm b} {g : Fin s → Bool → ComplexOrdinaryGerm c}
    (same : ∀ i side, g i side = alongInputs σ base (f i side)) :
    GermTuple.mk l c s g = GermTuple.front u ⟨n, b, s, f⟩ ∧
    AnalyticProfile.mk l c s g = AnalyticProfile.front u ⟨n, b, s, f⟩ := by
  subst l
  obtain ⟨j, zero, rfl⟩ := first
  obtain rfl : j = 0 := Fin.ext zero
  have eq : σ = Fin.succ := funext fun i => Fin.ext ((keep i).trans (Nat.add_comm _ _))
  subst σ
  have place : c = (Fin.cons (c 0) b : Space (n + 1)) := by
    funext a
    refine Fin.cases (by simp) (fun i => ?_) a
    rw [Fin.cons_succ, base]
  generalize hu : c 0 = u at *
  subst c
  have eg : g = fun i side => frontInputs u b (f i side) := funext fun i => funext (same i)
  subst g
  exact ⟨rfl, rfl⟩

#print axioms alongInputs.real
#print axioms front_tuples

end Hilbert16.CleanRoom
