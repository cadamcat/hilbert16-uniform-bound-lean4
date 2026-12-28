import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedOwningCoefficients
import Hilbert16.Blueprint.FlagCalculus.OwningFiniteSums
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
/-!
# Actual packet tails of the implicit coefficient functions

The finite coefficient formulas are fixed functions of the old independent
inputs. Their later transitions, ordinary terminal germs and supported
sources are constructed before the outer root is substituted.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- A local lifted comparison transports an actual representative and
its entire germ at the original independent point. -/
theorem LocalLiftedInclusion.sample {d : ℕ} {f g : LiftedFunction Tag d}
    (I : LocalLiftedInclusion f g) {lift : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt f lift x) :
    ∃ s : RepresentativeAt g lift x, r.value = s.value ∧
      f.value r.representative =ᶠ[𝓝 x] g.value s.representative := by
  obtain ⟨W, s, hW, hx, _, hdomain, htag, heq⟩ := I.represented r.representative x r.contains
  refine ⟨⟨s, hdomain hx, htag.trans r.same_lift⟩, heq hx, ?_⟩
  filter_upwards [hW.mem_nhds hx] with y hy
  exact heq hy

/-- Every independent real or imaginary coordinate derivative is an
identity of local germs before a path or graph is substituted. -/
theorem complexIndependentJet_eventuallyEq {d : ℕ} {f g : ComplexSpace d → ℂ}
    {x : ComplexSpace d} (h : f =ᶠ[𝓝 x] g) (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word f =ᶠ[𝓝 x] complexIndependentJet word g := by
  induction word with
  | nil => exact h
  | cons slot word ih =>
      have hd := ih.fderiv (𝕜 := ℝ)
      filter_upwards [hd] with y hy
      simp only [complexIndependentJet, hy]

/-- The coefficient belongs to the band after its extracted owning rate;
the last such depth is the ordinary terminal level. -/
def owningTailStart (band : Fin m) : Fin (m + 1) := ⟨band.val + 1, by omega⟩

/-- Full actual tail data for one fixed coefficient function. Both local
coverage directions retain every original independent-coordinate germ;
the tail has no artificial holomorphic central function.
Source: 04-calculus.tex:1033–1048,1080–1105. -/
structure AmbientCoefficientTail (S : RealSquarePacketSystem P)
    (band : Fin m) (a : ℝ) (i : Fin q) where
  atlas : LaterTailAtlas Tag F (n + q) (Fin.append b root) (owningTailStart band)
  data : LaterTailData S.context atlas
  toFixed : ∀ sign, LocalLiftedInclusion (atlas.raw sign ⟨owningTailStart band, 0⟩)
    (liftedOwningCoefficient P sign band a i)
  fromFixed : ∀ sign, LocalLiftedInclusion (liftedOwningCoefficient P sign band a i)
    (atlas.raw sign ⟨owningTailStart band, 0⟩)

abbrev AmbientCoefficientTails (S : RealSquarePacketSystem P) :=
  ∀ band : Fin m, ∀ a : ℝ, ∀ i : Fin q, AmbientCoefficientTail S band a i

end Hilbert16.Blueprint
