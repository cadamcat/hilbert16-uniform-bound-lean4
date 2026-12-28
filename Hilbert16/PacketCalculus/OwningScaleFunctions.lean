import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.LiftedEvaluation
/-!
# Actual current scale functions

The scale at a retained band is the exponential of its original logarithm.
Its common rooms and evaluations retain all original independent inputs.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}

namespace CurrentRoom

def scaleValue (R : CurrentRoom C sign band) (i : Fin m)
    (x : ComplexSpace (n + k)) : ℂ :=
  Complex.exp ((C.logarithm sign band i).value (R.logarithm i) x)

theorem scale_smooth (R : CurrentRoom C sign band) (i : Fin m) :
    ContDiffOn ℝ (⊤ : ℕ∞) (R.scaleValue i) R.domain :=
  (((C.logarithm sign band i).smooth (R.logarithm i)).mono
    (fun x hx => ((R.mem_domain x).mp hx).1 i)).cexp

theorem scale_overlap (R S : CurrentRoom C sign band) (htag : R.lift = S.lift)
    (i : Fin m) : Set.EqOn (R.scaleValue i) (S.scaleValue i) (R.domain ∩ S.domain) := by
  intro x hx
  apply congrArg Complex.exp
  exact (C.logarithm sign band i).overlap (R.logarithm i) (S.logarithm i)
    ((R.logarithm_lift i).trans (htag.trans (S.logarithm_lift i).symm))
    ⟨((R.mem_domain x).mp hx.1).1 i, ((S.mem_domain x).mp hx.2).1 i⟩

/-- A free current scale is exactly its independent coordinate throughout
the original common room. Source: 04-calculus.tex:95–109,356–367. -/
theorem free_scale (R : CurrentRoom C sign band) (l : Fin k)
    (x : ComplexSpace (n + k)) (hx : x ∈ R.domain) :
    R.scaleValue (F.freeNode l) x = x (Fin.natAdd n l) :=
  (R.flag_equations x hx).1 l

theorem free_scale_germ (R : CurrentRoom C sign band) (l : Fin k)
    (x : ComplexSpace (n + k)) (hx : x ∈ R.domain) :
    R.scaleValue (F.freeNode l) =ᶠ[𝓝 x] (fun y => y (Fin.natAdd n l)) := by
  filter_upwards [R.domain_open.mem_nhds hx] with y hy
  exact R.free_scale l y hy

end CurrentRoom

/-- The actual current scale on its original band, without assigning
holomorphicity to later smooth bands. Source: 04-calculus.tex:141–158,356–390. -/
def bandScale (C : PacketCore Tag F n b) (sign : Bool) (band i : Fin m) :
    LiftedFunction Tag (n + k) where
  Representative := CurrentRoom C sign band
  tag := CurrentRoom.lift
  domain := CurrentRoom.domain
  domain_open := CurrentRoom.domain_open
  value := fun room => room.scaleValue i
  smooth := fun room => room.scale_smooth i
  overlap := fun r s h => r.scale_overlap s h i

/-- The original band supplies local coverage of every current scale. -/
theorem bandScale_local_coverage {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (sign : Bool) (band i : Fin m) :
    ∀ z ∈ (T.geometry.room sign band).domain,
      ∃ (W : Set ℂ) (r : (bandScale C sign band i).Representative),
        IsOpen W ∧ z ∈ W ∧ (bandScale C sign band i).tag r = E.lift sign band ∧
          ∀ w ∈ W ∩ (T.geometry.room sign band).domain,
            T.input w ∈ (bandScale C sign band i).domain r :=
  bandMonomial_local_coverage E sign band 0

def bandScaleEvaluation {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (sign : Bool) (band i : Fin m) :
    LiftedEvaluation (bandScale C sign band i) (T.geometry.room sign band).domain T.input :=
  evaluationOfLocalCoverage _ _ _ (E.lift sign band)
    (bandScale_local_coverage E sign band i)

theorem bandScaleEvaluation_zeroth {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool)
    (band i : Fin m) (z : ℂ) (hz : z ∈ (T.geometry.room sign band).domain) :
    (bandScaleEvaluation E sign band i).jet [] z =
      (T.geometry.determination sign band).scale i z := by
  obtain ⟨W, room, _, hWz, htag, hcoverage⟩ :=
    bandScale_local_coverage E sign band i z hz
  have hroom : T.input z ∈ room.domain := hcoverage z ⟨hWz, hz⟩
  have hs := evaluation_jet_at_representative (bandScaleEvaluation E sign band i) hz
    ⟨room, hroom, htag⟩ []
  have hL := evaluation_jet_at_representative (E.logarithm sign band i) hz
    ⟨room.logarithm i, ((room.mem_domain _).mp hroom).1 i,
      (room.logarithm_lift i).trans (htag.trans (E.logarithm_lift sign band i).symm)⟩ []
  change (E.logarithm sign band i).jet [] z =
    (C.logarithm sign band i).value (room.logarithm i) (T.input z) at hL
  change (bandScaleEvaluation E sign band i).jet [] z = room.scaleValue i (T.input z) at hs
  rw [hs]
  change Complex.exp ((C.logarithm sign band i).value (room.logarithm i) (T.input z)) = _
  rw [← hL, E.logarithm_identity sign band i z hz]
  rfl

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.CurrentRoom.scale_smooth
#print axioms Hilbert16.PacketCalculus.CurrentRoom.scale_overlap
#print axioms Hilbert16.PacketCalculus.CurrentRoom.free_scale
#print axioms Hilbert16.PacketCalculus.CurrentRoom.free_scale_germ
#print axioms Hilbert16.PacketCalculus.bandScale
#print axioms Hilbert16.PacketCalculus.bandScale_local_coverage
#print axioms Hilbert16.PacketCalculus.bandScaleEvaluation
#print axioms Hilbert16.PacketCalculus.bandScaleEvaluation_zeroth
