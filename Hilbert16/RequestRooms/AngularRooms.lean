import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
/-!
# The angular rooms of a finite request

A finite request fixes its angular rooms together with its constants, ordinary neighborhoods,
backsteps and starting points, and a controlled family is taken in those rooms. The packet
estimates of the request are then asked on every controlled family of the request, with no room
left to the datum's choice. A family has one fixed join angle `ε` at each level for the good
contours of all its members, and one fixed side parameter. The request bounds them: the angle is
any sufficiently small fixed angle at most the request's join ceiling (every condition on it is an
upper bound, and the data extend to every more vertical good contour, so a refinement may lower
the ceiling), and the side parameter is at least the request's; a larger side parameter only
moves the outer sides inward. A band room of a test is a room of the request when it is a
buffered room: it ends within twice its side width above the outer side, the side width is at
most twice the minimal polynomial size at the test's buffer power, the buffer power exceeds the
side power by two (room for finitely many nested polynomial angular buffers and for an increase
of the side parameter), and the first band reaches below the real ray only within the angular
height `1/Λ_0`.
The datum-dependent conditions of a test, such as the backgrounds its determinations carry, are
not part of the rooms.
Source: `04-calculus.tex:34–52,128–133,291–304`; `03-separation.tex:36–43,91–99,115–147,191–204,1358`;
`02-flags.tex:581–634`.
-/

noncomputable section

namespace Hilbert16.Blueprint

/-- The angular parameters of the rooms of one family: one side parameter and one join angle at
each level, fixed with the rooms before the family is chosen.
Source: `03-separation.tex:36–54,191–204,1358`; `02-flags.tex:581–617`; `04-calculus.tex:46–52`. -/
structure AngularParameters (m : ℕ) where
  /-- The side parameter of the barriers. -/
  side : ℝ
  /-- The join angle of the good contours at each level. -/
  epsilon : Fin m → ℝ

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}

/-- The rooms of a test of a finite request are angular rooms at the parameters `p`: the test's
join angles are `p.epsilon` and its side weight is `p.side`, each band room ends within twice its
side width above its side, its side width is at most twice the minimal polynomial size at the
test's buffer power, that power exceeds the side power by two, and the first band reaches below
the real ray only within angular height `1/Λ_0`.
Source: `04-calculus.tex:36–37,46–52,128–133`; `03-separation.tex:36–43,120–124,138–140`;
`02-flags.tex:581–634`. -/
def PacketTest.InAngularRoomsAt (T : PacketTest F n b R) (p : AngularParameters m) : Prop :=
  (∀ j, T.geometry.epsilon j = p.epsilon j) ∧
  T.geometry.sideWeight = p.side ∧
  (∀ sign j u, (T.geometry.room sign j).start < u →
    (T.geometry.room sign j).upper u ≤
        (T.geometry.room sign j).side u + 2 * (T.geometry.room sign j).sideWidth u ∧
      (T.geometry.room sign j).sideWidth u ≤
        2 / (T.geometry.constant * T.path.rate j u *
          (1 + T.path.referenceLog j u) ^ T.geometry.bufferPower)) ∧
  T.geometry.sidePower + 2 ≤ T.geometry.bufferPower ∧
  ∀ sign (j : Fin m), j.val = 0 → ∀ u, (T.geometry.room sign j).start < u →
    -(1 / T.path.rate j u) ≤ (T.geometry.room sign j).lower u

/-- A controlled family of a finite request is in the request's angular rooms when its members
are in the rooms at one common set of parameters: one side parameter, at least the request's,
and one join angle at each level. Each angle is at most the request's join ceiling
(`PacketTest.InAngularRoomsAt.epsilon_le`; `ControlledPacketTests.InAngularRooms.iff_ceiling`):
the ceiling bounds the actual common angle, any sufficiently small fixed angle serves the request,
and a refinement may lower it. The packet estimates of the request are asked on every such
family.
Source: `04-calculus.tex:46–52,131–133,291–304`; `03-separation.tex:36–43,91–99,115–147,191–204,1358`;
`02-flags.tex:581–617`. -/
def ControlledPacketTests.InAngularRooms {ι : Type} (A : ControlledPacketTests F b R ι) : Prop :=
  ∃ p : AngularParameters m, R.minimumSideWeight ≤ p.side ∧ ∀ i, (A.test i).InAngularRoomsAt p

end Hilbert16.Blueprint
