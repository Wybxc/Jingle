module

public import Jingle.BI.Base
public import Jingle.Std.CoPset

/-! Optional mask-changing updates. No law mentions a temporal modality. -/

@[expose] public section
namespace Jingle
open Jingle.Std OrderOps Connectives

class MaskedUpdate (PROP : Type u) [OrderOps PROP] [Connectives PROP] where
  shift : CoPset → CoPset → PROP → PROP
  subset {E F : CoPset} : F ⊆ E → entails emp (shift E F (shift F E emp))
  mono {E F : CoPset} {P Q : PROP} : entails P Q → entails (shift E F P) (shift E F Q)
  trans {E F G : CoPset} {P : PROP} : entails (shift E F (shift F G P)) (shift E G P)
  mask_frame_right_strong {E F D : CoPset} {P : PROP} :
    E ## D → entails (shift E F (imp (Connectives.pure (F ## D)) P))
      (shift (E ∪ D) (F ∪ D) P)
  frame_right {E F : CoPset} {P R : PROP} : entails (sep (shift E F P) R) (shift E F (sep P R))

end Jingle
