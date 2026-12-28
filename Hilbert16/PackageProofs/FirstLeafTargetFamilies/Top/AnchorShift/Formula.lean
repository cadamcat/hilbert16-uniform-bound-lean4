import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Evaluation
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Geometry
/-!
# Transport of formula data along the same geometry

Source: 03-separation.tex:91–112,799–817,1211–1287.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift

open Set Filter Hilbert16.Blueprint
open scoped Topology

lemma packetAtom_lift_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep backstep hle)}
    (hp : U.path = T.path) (ho : U.ordinary = T.ordinary)
    (hg : HEq U.geometry T.geometry)
    (E : PacketEvaluation C T) (a : PacketAtom C) :
    (a.evaluation (transportPacketEvaluation hp ho hg E)).lift =
      (a.evaluation E).lift := by
  cases a <;> rfl

lemma packetAtom_domain_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep backstep hle)}
    (hp : U.path = T.path) (ho : U.ordinary = T.ordinary)
    (hg : HEq U.geometry T.geometry)
    (E : PacketEvaluation C T) (a : PacketAtom C) :
    a.domain (transportPacketEvaluation hp ho hg E) = a.domain E := by
  cases a with
  | raw sign α => rfl
  | backgroundRaw l sign α => rfl
  | background sign j l => exact congrArg BandRoom.domain (geometry_room_eq hp hg sign j)
  | logarithm sign j l => exact congrArg BandRoom.domain (geometry_room_eq hp hg sign j)
  | cutoff c => rfl

lemma packetAtom_jet_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep backstep hle)}
    (hp : U.path = T.path) (ho : U.ordinary = T.ordinary)
    (hg : HEq U.geometry T.geometry)
    (E : PacketEvaluation C T) (a : PacketAtom C) :
    (a.evaluation (transportPacketEvaluation hp ho hg E)).jet =
      (a.evaluation E).jet := by
  cases a <;> rfl

def transportFormulaEvaluation {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {backstep : ℝ} {hle : R.backstep ≤ backstep}
    {T : PacketTest F n b R} {U : PacketTest F n b (R.withBackstep backstep hle)}
    (hp : U.path = T.path) (ho : U.ordinary = T.ordinary)
    (hg : HEq U.geometry T.geometry)
    (E : PacketEvaluation C T)
    (f : PacketFormula C) (D D' : Set ℂ) (hD : D' = D)
    (FE : FormulaEvaluation E f D) :
    FormulaEvaluation (transportPacketEvaluation hp ho hg E) f D' where
  atom_domains := by
    intro a ha
    rw [hD, packetAtom_domain_eq hp ho hg E a]
    exact FE.atom_domains a ha
  jet := FE.jet
  local_formula := by
    intro z hz
    rw [hD] at hz
    obtain ⟨W, v, hW, hzin, hrep, hreg, hjet⟩ := FE.local_formula z hz
    refine ⟨W, v, hW, ?_, ?_, hreg, ?_⟩
    · rw [packetTest_input_eq T U hp ho]
      exact hzin
    · intro a ha
      obtain ⟨r, htag, hWdom, heqOn⟩ := hrep a ha
      refine ⟨r, ?_, hWdom, heqOn⟩
      rw [packetAtom_lift_eq hp ho hg E a, htag]
    · intro word
      rw [packetTest_input_eq T U hp ho]
      exact hjet word

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift
