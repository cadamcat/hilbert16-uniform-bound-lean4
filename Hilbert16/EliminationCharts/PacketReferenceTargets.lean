import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.EliminationCharts.ImplicitGraphScales
/-!
# Exact reference sequences in cofinal packet rooms

Each finite ordinary request admits a literal tail of any genuine regime
witness. Universal target cofinality therefore retains that same reference
sequence, with explicit indices, in restricted and implicit graph rooms.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Every finite request contains a literal tail of the specified original
regime, with all its actual samples and the same saturated flag.
Source: `03-separation.tex:78–112`; `05-elimination.tex:43–48`. -/
theorem packetRegime_targets_tail (W : PacketRegimeWitness C) (O : PacketRequest m n k b) :
    ∃ N : ℕ, ∃ T : PacketTargets C O, ∀ q, T.point q = W.point (q + N) := by
  have hcomplex : Tendsto (fun q => fun j : Fin n =>
      (W.point q (Fin.castAdd k j) : ℂ)) atTop (𝓝 (fun j => (b j : ℂ))) := by
    apply tendsto_pi_nhds.mpr
    intro j
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_pi_nhds.mp W.ordinary_converges) j)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcomplex.eventually
    (O.ordinary.smaller_open.mem_nhds O.ordinary.contains_germ))
  refine ⟨N, {
    firstBand := C.firstBand
    firstBand_zero := C.firstBand_zero
    point := fun q => W.point (q + N)
    point_admissible := fun q => W.admissible (q + N)
    lift := fun q => C.realLift (W.point (q + N))
    lift_real := fun _ => rfl
    central := fun q => C.realCentral _ (W.admissible (q + N))
    logarithm := fun q i => C.realLogarithm _ (W.admissible (q + N)) i
    background := fun q i => C.realBackground _ (W.admissible (q + N)) i
    logarithm_real := fun q i => C.real_logarithm_values _ (W.admissible (q + N)) i
    background_real := fun q i => C.real_background_values _ (W.admissible (q + N)) i
    ordinary_range := fun q => hN (q + N) (by omega)
    flag := W.flag.tail N
    flag_saturated := W.flag_saturated.tail N
    flag_scale := fun q i => W.flag_scale (q + N) i
    flag_background := fun q i => W.flag_background (q + N) i
  }, fun _ => rfl⟩

/-- A property holding eventually on every genuine target of one request
holds eventually on the original regime itself, with no new subsequence. -/
theorem packetRegime_eventually_of_targets (W : PacketRegimeWitness C)
    (O : PacketRequest m n k b) (property : Space (n + k) → Prop)
    (h : ∀ T : PacketTargets C O, ∀ᶠ q in atTop, property (T.point q)) :
    ∀ᶠ q in atTop, property (W.point q) := by
  obtain ⟨N, T, hpoint⟩ := packetRegime_targets_tail W O
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp (h T)
  refine eventually_atTop.mpr ⟨Q + N, fun q hq => ?_⟩
  have hp := hQ (q - N) (by omega)
  rwa [hpoint, Nat.sub_add_cancel (by omega : N ≤ q)] at hp

/-- A packet restriction retains every specified original regime eventually,
rather than only the restriction's own selected witness. -/
theorem packetRestriction_eventually_mem_regime {D : PacketCore Tag F n b}
    (H : PacketRestriction C D) (W : PacketRegimeWitness C) (O : PacketRequest m n k b) :
    ∀ᶠ q in atTop, W.point q ∈ D.realDomain := by
  obtain ⟨O', _, htargets⟩ := H.cofinal O
  exact packetRegime_eventually_of_targets W O' (fun x => x ∈ D.realDomain) htargets

/-- Shared background atlases and selected lifts identify their actual real
background functions on a common room. -/
theorem realBackgroundFunction_eq_of_shared_backgrounds (C D : PacketCore Tag F n b)
    (hbackground : D.background = C.background) (hband : D.firstBand = C.firstBand)
    (hlift : D.realLift = C.realLift) {x : Space (n + k)}
    (hC : x ∈ C.realDomain) (hD : x ∈ D.realDomain) :
    D.realBackgroundFunction x = C.realBackgroundFunction x := by
  funext i
  obtain ⟨s, hs⟩ : ∃ s : RepresentativeAt (C.background true C.firstBand i) (C.realLift x)
      (fun j => (x j : ℂ)), s.value = (D.realBackground x hD i).value := by
    rw [← hbackground, ← hband, ← hlift]
    exact ⟨D.realBackground x hD i, rfl⟩
  have heq : s.value = (C.realBackground x hC i).value :=
    (C.background true C.firstBand i).overlap s.representative
      (C.realBackground x hC i).representative
      (s.same_lift.trans (C.realBackground x hC i).same_lift.symm)
      ⟨s.contains, (C.realBackground x hC i).contains⟩
  have hc := congrArg Complex.re ((D.realBackground_identity x hD i).symm.trans
    (hs.symm.trans (heq.trans (C.realBackground_identity x hC i))))
  exact hc

/-- Restricting to any admitted tail retains the literal old points,
their full ordinary limit and their original saturated flag. -/
def packetRestriction_regime_tail {D : PacketCore Tag F n b}
    (H : PacketRestriction C D) (W : PacketRegimeWitness C) (N : ℕ)
    (hN : ∀ q, W.point (q + N) ∈ D.realDomain) : PacketRegimeWitness D where
  point := fun q => W.point (q + N)
  admissible := hN
  ordinary_converges := W.ordinary_converges.comp
    (show Tendsto (fun q : ℕ => q + N) atTop atTop from
      (show StrictMono (fun q : ℕ => q + N) from fun _ _ h => Nat.add_lt_add_right h N).tendsto_atTop)
  flag := W.flag.tail N
  flag_saturated := W.flag_saturated.tail N
  flag_scale := by
    intro q i
    have hband : D.firstBand = C.firstBand :=
      Fin.ext (D.firstBand_zero.trans C.firstBand_zero.symm)
    rw [← D.realScale_identity _ (hN q),
      realScaleFunction_eq_of_shared_logarithms C D H.logarithm hband H.lift
        (W.admissible (q + N)) (hN q), C.realScale_identity _ (W.admissible (q + N))]
    exact W.flag_scale (q + N) i
  flag_background := by
    intro q i
    have hband : D.firstBand = C.firstBand :=
      Fin.ext (D.firstBand_zero.trans C.firstBand_zero.symm)
    have heq := realBackgroundFunction_eq_of_shared_backgrounds C D H.background hband H.lift
      (W.admissible (q + N)) (hN q)
    rw [D.realBackground_identity]
    change W.flag.background (q + N) i = D.realBackgroundFunction (W.point (q + N)) i
    rw [heq]
    have hw := W.flag_background (q + N) i
    rw [C.realBackground_identity] at hw
    exact hw

/-- The actual restricted packet admits a literal tail of any specified
old regime, with no dependence on its data record's selected anchors. -/
theorem packetRestriction_regime_tail_exists {D : PacketCore Tag F n b}
    (H : PacketRestriction C D) (W : PacketRegimeWitness C) (O : PacketRequest m n k b) :
    ∃ N : ℕ, ∃ V : PacketRegimeWitness D, ∀ q, V.point q = W.point (q + N) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (packetRestriction_eventually_mem_regime H W O)
  exact ⟨N, packetRestriction_regime_tail H W N (fun q => hN (q + N) (by omega)),
    fun _ => rfl⟩

section ImplicitGraph

variable {q : ℕ} {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}
  {B : RealOrdinaryBranch R.problem} {tails : AmbientCoefficientTails S}
  {basis : OldImplicitTailBasis S} {L : OldImplicitTailLibrary S tails basis}
  {G : LiftedImplicitGraph S R B} {A : ImplicitTailAtlases L G}
  {GA : ImplicitGraphPacketAtlases A}

/-- Universal graph cofinality retains the erased points of every actual
old reference sequence, with its original indices.
Source: `04-calculus.tex:998–1004,1080–1087`. -/
theorem implicitGraph_eventually_mem_regime (GA : ImplicitGraphPacketAtlases A)
    (W : PacketRegimeWitness S.context)
    (O : PacketRequest m (n + q) k (Fin.append b root)) :
    ∀ᶠ a in atTop, eraseGraphState (W.point a) ∈ GA.context.realDomain := by
  obtain ⟨O', _, htargets⟩ := GA.cofinal O
  exact packetRegime_eventually_of_targets W O'
    (fun x => eraseGraphState x ∈ GA.context.realDomain) htargets

/-- The same exact old references enter every solved-coordinate packet
room eventually; their indices are unchanged. -/
theorem implicitRealField_eventually_mem_regime (D : ImplicitGraphPacketData GA)
    (j : Fin q) (W : PacketRegimeWitness S.context)
    (O : PacketRequest m (n + q) k (Fin.append b root)) :
    ∀ᶠ a in atTop, eraseGraphState (W.point a) ∈ (D.realField j).core.realDomain := by
  simpa only [ImplicitGraphPacketData.realField, GA.coordinate_domain] using
    implicitGraph_eventually_mem_regime GA W O

/-- The full solved-coordinate packet has the positive support required
by a later elimination chart, on both sides. -/
theorem implicitRealField_positive (D : ImplicitGraphPacketData GA) (j : Fin q) :
    (D.realField j).Positive := GA.coordinate_positive j

end ImplicitGraph

end Hilbert16.EliminationCharts

#print axioms Hilbert16.EliminationCharts.packetRegime_targets_tail
#print axioms Hilbert16.EliminationCharts.packetRegime_eventually_of_targets
#print axioms Hilbert16.EliminationCharts.packetRestriction_eventually_mem_regime
#print axioms Hilbert16.EliminationCharts.realBackgroundFunction_eq_of_shared_backgrounds
#print axioms Hilbert16.EliminationCharts.packetRestriction_regime_tail
#print axioms Hilbert16.EliminationCharts.packetRestriction_regime_tail_exists
#print axioms Hilbert16.EliminationCharts.implicitGraph_eventually_mem_regime
#print axioms Hilbert16.EliminationCharts.implicitRealField_eventually_mem_regime
#print axioms Hilbert16.EliminationCharts.implicitRealField_positive
