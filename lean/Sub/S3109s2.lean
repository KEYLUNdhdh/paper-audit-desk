import Mathlib
import Audit.A3109
import Audit.A3109s2

set_option autoImplicit false

namespace Sub.S3109s2

theorem solution : Audit.A3109.claim_2 ↔ Audit.A3109s2.claim_1 :=
  ⟨fun h t v ht => h t v ht.1 ht.2.1 ht.2.2, fun h t v h1 h2 h3 => h t v ⟨h1, h2, h3⟩⟩

end Sub.S3109s2
