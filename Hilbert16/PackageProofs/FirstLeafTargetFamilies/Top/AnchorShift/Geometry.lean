import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Geometry and input identities under a larger backstep

Source: 03-separation.tex:91–112,799–817,1211–1287.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift

open Set Filter Hilbert16.Blueprint
open scoped Topology

lemma geometry_room_eq {m k : ℕ} {F : FlagSignature m k}
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2)
    (sign : Bool) (j : Fin m) :
    G1.room sign j = G2.room sign j := by
  subst hp
  cases hg
  rfl

lemma geometry_commonStart_eq {m k : ℕ} {F : FlagSignature m k}
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2) :
    G1.commonStart = G2.commonStart := by
  subst hp; cases hg; rfl

lemma geometry_constant_eq {m k : ℕ} {F : FlagSignature m k}
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2) :
    G1.constant = G2.constant := by
  subst hp; cases hg; rfl

lemma geometry_error_eq {m k : ℕ} {F : FlagSignature m k}
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2) :
    G1.error = G2.error := by
  subst hp; cases hg; rfl

lemma geometry_epsilon_eq {m k : ℕ} {F : FlagSignature m k}
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2) (j : Fin m) :
    G1.epsilon j = G2.epsilon j := by
  subst hp; cases hg; rfl

lemma geometry_sidePower_eq {m k : ℕ} {F : FlagSignature m k}
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2) :
    G1.sidePower = G2.sidePower := by
  subst hp; cases hg; rfl

lemma geometry_determination_logarithm_eq {m k : ℕ} {F : FlagSignature m k}
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2)
    (sign : Bool) (j l : Fin m) (z : ℂ) :
    (G1.determination sign j).logarithm l z = (G2.determination sign j).logarithm l z := by
  subst hp; cases hg; rfl

lemma geometry_determination_background_eq {m k : ℕ} {F : FlagSignature m k}
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2)
    (sign : Bool) (j l : Fin m) (z : ℂ) :
    (G1.determination sign j).background z l = (G2.determination sign j).background z l := by
  subst hp; cases hg; rfl

lemma geometry_determination_scale_eq {m k : ℕ} {F : FlagSignature m k}
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2)
    (sign : Bool) (j : Fin m) (z : ℂ) :
    (G1.determination sign j).scale j z = (G2.determination sign j).scale j z := by
  subst hp; cases hg; rfl

lemma geometry_determination_any_scale_eq {m k : ℕ} {F : FlagSignature m k}
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2)
    (sign : Bool) (j l : Fin m) (z : ℂ) :
    (G1.determination sign j).scale l z = (G2.determination sign j).scale l z := by
  subst hp; cases hg; rfl

lemma packetTest_input_eq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {backstep : ℝ} {hle : R.backstep ≤ backstep}
    (T : PacketTest F n b R) (U : PacketTest F n b (R.withBackstep backstep hle))
    (hp : U.path = T.path) (ho : U.ordinary = T.ordinary) :
    U.input = T.input := by
  funext z
  dsimp [PacketTest.input]
  rw [hp, ho]

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift
