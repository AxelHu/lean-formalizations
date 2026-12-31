"""Verify the sampled physical flag readings in volume B.
Default: isolated build and kernel replay of the entire local closure.
Optional cache folders only supply objects with both SHA-256 pins.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
PIN = "718c7450b1c71325da75f55ed386fa8d35541c4d"
BASE = {
    "Paired.Family": (
        "78b973b23d7ad000e6084321b1193efa6dcdb37c4f613cb546540ed730bbd909",
        "6c897f4c661bf67a5fdf5789ed23439ada40c905d14be3e9917a29cd2ed12aeb"),
    "Paired.Stationarity": (
        "b26c46675e46a0cab371e64909f9a84735db7859edbb7a496f0938436fc049f0",
        "ebceb4f7c130d70bbd0cf6710e9288610ab58e5388386199db21fb5754b3df36"),
    "Paired.Tilt": (
        "f69756e3546472c339953cdd414808ace66bd3ea4343cc35df328f614f73f5e5",
        "d7363044f4600d2018af9a96f43b49f5b08498c2d5bb3f99ca1a2b0838fc124f"),
    "Paired.SmallBall": (
        "d60e95f4589aa31b11542f0d8a4b79bd5d39fa97d35e516cddca14b25923819e",
        "31d33c27e84b67132d88adfb7eee51881de0f486944c1552716c5f12a6985a05"),
    "Paired.Coupling": (
        "3f6483dde809e8dc8c00cd9a6c3d5b231bf6f145b6f512fe274902a6d4fcf64c",
        "1a7a1e8c3c2b0234f430857b1ef146e2ea29d3ef40520390479757efa9d1cbd3"),
    "Paired.Homogeneous": (
        "fa155d6a10643ccc2a763b19cb40703d656f6aa37c89f36895c4f53c4745f5e3",
        "ee6d477240a3442c9bb010bd7aacb72bcc15633a8fcbc478e554425232bee2da"),
    "Paired.Tensor": (
        "b6b0ccb3af8d490389a1ef182517e5bda7ab27fd3f2ee05d997f44947e4fcdbd",
        "238b77e8bd8ae866bfdf8e295a77a54bb0c70f69820701db900e038624b9d1ff"),
    "Paired.Affine": (
        "f68ee0de3a623aac25472b7633f2ce22ec2fcb2427b77f92a049a81a1a29888e",
        "5eb597a8dc85ffa6f43c3129d94c28de94a390276ca063b3d8c6170a640e69ea"),
    "Paired.Moment": (
        "c77d964f6fb942e547ff0f3c9ba5c48fd0dde6323fc088be834b8d5f65431b5d",
        "1274157f77f8346154a32a638549a90c12d6b17914f4b51e258c9a98bde7345c"),
    "Paired.Joint": (
        "b1daded22114ca1544681238533aca38e01132b6463feff0a998d7a1acd04fef",
        "c13a56fd11b5da20665f01f29dff99ce415d9443265ce59d780f2328d691fafb"),
    "Paired.Rigidity": (
        "60364b94bc6440c5946c475726bd4e76c6925edef8e201931324a1990c08aeb6",
        "008d2b13be7fa9d940ac3a3a3251175afee3f272d94c11e8e9aa6e3bf6ef41b7"),
    "Paired.Invisible": (
        "d0d1631c97c86aa2354eb4d98d6871ba759d395bd3a462a69868ec869c1c43fb",
        "640cbb2e81f84416148005ac6e3a3c7ef46cae5d0fa2b9b1ddb3f4ecd6c32d7c"),
    "Paired.Central": (
        "aebe07815504bbdd19384bfb0d38f94427ee1b2ec4eac875877c3027fb7a8864",
        "feee7b0ccdcfb6844d7986659e91e778fed4de4a19157c37e12648a080520c4d"),
    "Paired.Symmetries": (
        "bd2a14aded73e7d01925a05e9c79a1b8977161b451012ac3e61c6baee71231a2",
        "c8bb33ceab77ffcea1377c5855ddba18b6da331b3daedfa5821f254d0f63b457"),
    "Paired.Regular": (
        "8e8c77c64c6cabd94b4d68b86baf98091e2f3b1b5831f0615814af6b634f3012",
        "430e57de5b083c6e450a5e342d2ccd1b98f93b808b34af62a55ad878107b9207"),
    "Paired.Spanning": (
        "e5b90dca6115191ef2dbd589e880338972b34f253c359fc24cf979131fe7cc08",
        "222eca0c7bf8d56635defeb9db8cdbc58b664ea564e888d0712a40bf98ec5584"),
    "Paired.Blocks": (
        "f4d69df86aac73ea0ce59a2412bb0717ac05199f74edb6882536cb286f7c0d1c",
        "80af442808b6e27dd86f4c0aacdacf9a45b5ba5ced5d98b28091c267cd5962e1"),
    "Paired.Powers": (
        "f43892e2dfcbfbeddae979876f08b16d91de06c2c8414869681ff6b0fc763810",
        "148f25c13f2fb07acd1a30a7bebcbb1d20ebcc14f6e48c6e3dfacaf2819c6935"),
    "Paired.LogMoment": (
        "75660be98e3a40618576703bc05ead6845ff606109c8ae8175e1bb17fed5baef",
        "48eb109aec70e9304510ee740dcb0cf04d7060d84774758bc7aed60c28847569"),
    "Paired.Area": (
        "fb403c6be8accee5cf35476878f65d6ad6eb44dbbd21dba6124c569d3d3312e6",
        "f06e12dc7b2e4ba58ea67d68d4cef5bbb7be2be8ad7bed60f36030251de71dc0"),
    "Paired.Direction": (
        "04a664f4871e0e7e7a612ee59784c702c68ffaca898bd63f7deceaaed5c0c9bc",
        "0dc910c4c873ab4b6dd30de8c6b5853484e02b1272c7a504485992d1b825f73d"),
    "Paired.Endpoint": (
        "1354536f4034effbe3a74077856524b48fc05d45f892bef6131553c72bbc6815",
        "fb4d7217665b632376354cbcd56a64fbc6ec68af1ac4f035113ac6445c4b15ed"),
    "Pullback.Family": (
        "2c5af39f5b3d8fef8a93ecab10140f8e598cf84b5e77c5b60cbb851020a074f3",
        "6a260ef185404292371632b445ea160d9b6341f2d3fa691befda0ac8a98382d4"),
    "Pullback.Fields": (
        "dd5ce3c07ba9e8b9fca035ccbc21a8f03ee03897ef0692aa09a72c5ef878d710",
        "bcbd19516eb51d6ec772418d5c589ad5c6db4270243f5e27b00f207e8954fad2"),
    "Pullback.Words": (
        "8645c7631bb95622005fe813899472a95b06832d8f1448b54dab548bd3fbd2f5",
        "7d899904e8159abb1a295adab87d0d70ff302ae6a5bb43e7176ae504e078c163"),
    "Pullback.Budget": (
        "d74cc12c94fd3f351d3d2cfed8108b2f316e9de3a85dc5a3f01531b17b918bdd",
        "d29890edfd6d707095e5025ace7f0e33597f3192e985fed05791076bfb99bded"),
    "Pullback.Escape": (
        "78cdefe1edd123be6ce26875e51791c65354648b3a1d7eaf08ea05ac5fa79501",
        "f3251301099db20faf4131be8a605f25a7c14497b184ee4cb74a810e8edf92b6"),
    "Pullback.Motion": (
        "b6b1ecc16a4bde0c63686090ce4c26800267f2d5582a9ff9ed8096cd13cff49b",
        "f2a5be2be2ae0d4c708a2b439c59d682151f12b39b3be9500373ff978e373a29"),
    "Pullback.Endpoint": (
        "130bd9e80b23b09d21a638e029a2d8462cce71e3eb87ab0d0bbf460cc63d4b98",
        "5d7b83810958303ec14ed0dc243d70f50d0405dd31ec66fb799bf337fec164bd"),
    "Alignment.Area": (
        "68ad348b2d12a2bd1dc3b0967bb43bfc8df5eeb08efeaf95119e4093989f066c",
        "d994d3054c00920f822653a10d61e60ddbc992ed40c0fb973e7325a1244e8e50"),
    "Alignment.Products": (
        "f83acdc01040f2702d44ff41ce96ab25999d112b312fb475b146621e52229239",
        "b6903e6ca53dbf23d207331787f7f175f051f9782d4334118814e46f3339385d"),
    "Alignment.Loss": (
        "18a791718a718f38385bd2abdfe605024666c9b17d8fc9715583e30eacbb523b",
        "ea687d704bacdf34f33694e53b0dcafb2498ca0c6841f355c6173b45684368e2"),
    "Alignment.Angles": (
        "aea6575d22bf169b532fa236e31d7ee356866c0ffb0c6e0c69e7ee817fa61372",
        "740e118767338eee80dbc6c6bee823993f456182cbcfe6d320c6349b0b4b9d6a"),
    "Alignment.Frames": (
        "e45460c3914a8fd7e83cd85ec5bd37d47e61aa10294f50b5be4a2d7ce36c5461",
        "729f64732ac93755fbbcbed9a6751d52f1678e8474343b03346306f1c1f9b480"),
    "Alignment.Patches": (
        "7e4bdec4e3efaa698c987abc279c987c6b6fa605e643635ccc8ba300ab6215ff",
        "020a37ce88ad8b867c081292dcfc6cd670ee0db0639a0e1dffe83f7003042231"),
    "Alignment.Endpoint": (
        "bb650e9cfd078676c2472e69ad46118b062ce983e745b97f51e0952857c61196",
        "9f7052f43892f8df56fde913e5b9d42552647895d51571f9498a60b3f7fe78b1"),
    "Tempo.Word": (
        "5aef82d18cad718a18f498fc1bb5d1c8de662054ae4be00c0dd8638db1f870e7",
        "33e8c10759ec45215da10e8d8da2032c978558ac7f916d2955d9899f67373f00"),
    "Tempo.Changes": (
        "f505bfac4f1bd8c9ed074bd7dd600bac29bb89c29658adcf81a5733656f9c996",
        "f9f9d92235f10945703f87790d1eaeb3ad9cff7c39bf3ef0e312e2223c681ba5"),
    "Tempo.Laplace": (
        "37e9f92abb0a6334aaab48dbbb1550510b6ed33d2da5a129f2609e3bfd968994",
        "b04a7e4179854e5625761ececdebb3a12ac1a4c28e0576b6e06c6770fce88cb2"),
    "Tempo.Operator": (
        "e3283e065115e6aa1dc36bea998b9942c152c440f7282bc022f45d1db9072d1c",
        "a7cbf70f6101d84b9d4a66a6d01caaf1345bfb1ad10a0719a6d25d5a49f643a6"),
    "Tempo.Rate": (
        "112d41e236e4cf371faa41288246870640a5a500da1f2f8b3b19994367a2ce59",
        "9c0e20661b8eb3766082fbf22397c3fd3c0ab1213422e6b847c7247d2776fba1"),
    "Tempo.Prediction": (
        "b79efffb520004cb17de635abaa31aaf3b250d9d18f88a49ad85a37f6970a94f",
        "6a4b83e83c70e5e5351dca94f88a08c5c3a2602ad52c7312c1988a0b426bfe39"),
    "Tempo.Concatenation": (
        "b83fe9dc40b54e79ab70f4eca94732518362cfcae0ff52286b1c3970557abcd6",
        "05b562b3e339b197c8086f5950fbfeb567e2a84716e27cf0c2eb2a717c0cdaf1"),
    "Tempo.Endpoint": (
        "fb366d11fe0f66cb5eaf546cb84a33de3184d7eff3d90ce0c2842008b5b451d7",
        "cc2120fe78536d38f2c960706cca849bb38c4724bdb57bb6f76295237556febd"),
    "Band.Means": (
        "f6c884055fe3e22e5175c18e8d446288efb59bd9c134c69bfecafa7bd63908c2",
        "0277cff14af7612cc53d2081ca633e27f9bc4228e9b8b5f87f333ab88cb8bb8e"),
    "Band.Terminal": (
        "35f802feb63824ced18494558c8f24e2d45033457247155ea6476f87c95c331e",
        "b67d9d452bf76364f15f3b8e3ac1bbabad1cbbed07bb205d7f797851d7156487"),
    "Band.Uniform": (
        "1379566a0cc04d0cbe2ff0576a05258bd19d8da6d550b81aae81a9f8ee1045c0",
        "2c7c8c4e2d3b01dc0ef8bbc5ea27b22ccab21c5fecb75bbdd3049e8860e55f32"),
    "Band.Iteration": (
        "08cb623fb2dda377514775ff7cfb77f983f5c9b4369bbfbcae75aa0d80b0bc4a",
        "2deaf89f4750878048f2a559701245610faffbc20328b51ed23ae62209eb0d14"),
    "Band.Frequency": (
        "48cd2a55ca958f8a5254bdc387ee0eeecca6c2dff8b787db7df3fef1ef9631cd",
        "3f7b1009a92f77a2b0eb95bc0405c4bc29101588401c805815b1f4a55757d9b3"),
    "Band.EndWord": (
        "b084cf8ad1969c9938089af778f8af7aa35a1602afe3a417fcdae1e30772fa63",
        "7480fcba914e5baf242bb71bbf06e129c44d3516d8f7379887fb48d104848375"),
    "Band.Replacement": (
        "57c1535761bf9a095bd92c6e19740c11a3c188b662d09ff227cf7e1fe00824ce",
        "c6edbe32def680cc06b6726c7b6d7d4238ce48384bdb960503c4d44c8b0ddb6a"),
    "Band.Quotients": (
        "8fdbb53b26b4d6ee872849a797a16a182e6aaee46357f54254e4fd9963ee3e7c",
        "ae962de288315d3a0570ba518119c126aebb005de322f7ab2fe6411c01486561"),
    "Band.Endpoint": (
        "eee262621a1c6cc629ad2d3caec351843a72e94e48dc73e89b35c50f175adf88",
        "eb4f1c3b3f1727306f98de5854f7487cd0b5e536fea1d2707c205daf56cda46a"),
    "Displacement.Scale": (
        "107a96c882c794a6ecf255e7095d4fe353d5dad9a97f0eff5f680814ffb61dad",
        "376424418af857a5644ff46000149e375a3c58d0718a2254148cf8e6bd47d271"),
    "Displacement.Motion": (
        "362d49acfb9f7df6514b2b7c52cc812137689e76f3760f6a9e42fa4cceb7e85d",
        "26c16eef129a06e870481a11db868d5590a21cccbe70251982fa53f4ef291431"),
    "Displacement.Sections": (
        "066e7d8441beee59d03589eef474c62205faa038baced3bbb949386be866ab53",
        "6d69057e178d76113ac5287a560fb51d1cd9ccfe8ec1304d0941eadd335409f9"),
    "Displacement.Experiments": (
        "707b3d4398336fb2997019440c2e9c86ffa6b1e0681b898fc627d71806c29535",
        "9c2a3ab1b12c47388652631079f87d8f9a22b7374da1c4053f9d5b5742eb2b9a"),
    "Displacement.Words": (
        "2341242a6dff47bcb1fd9e579e7d56a6cffc55a5416a56efc6c342a9cdce7b06",
        "bc246e56b77eaa62c2a7c2be2d96b8b5f4c199c654a0d4152f58f850a015e6b5"),
    "Displacement.Budgets": (
        "e6ab7753142e3f9de7324f1c74e9a7f5b2c7455999b62b5b30db8c6d76a46c54",
        "be7f171b75ab8a8d0d12c8b95c90fd26eaa52ba283c3d5351eeb213de7bb0963"),
    "Displacement.Endpoint": (
        "c3200d1d1070e6d10745da5ef2ff8ee3f40f196aa16746d63cd7873b63834a26",
        "80e90bbc3327bbf0ec1fb4b8693481e43b7ed5f72bfa1255b6b9f4028293ef3a"),
    "LocalTest.Information": (
        "3a04adf288f11e2c7e91ce4bc1e4a47b85923a6ba0289f07a7ea2796dddea8f0",
        "679c46aa13f7f2c2948cdd2f946ae815eb4cf9652d5321f688352f75d61cc5d3"),
    "LocalTest.Partitions": (
        "c9ba43c09cc719b4e10d0b2042946fa06f491b02af3e95e541c4898a89549db5",
        "676c70c3e99cc511f49b7d0444a385a7c2d966c369a9cedd2a8720ddefea7f8c"),
    "LocalTest.Radii": (
        "14752dc4dfbdb3ef76e89b585e05dc31a1319a595d9f347580817540b309ca7f",
        "0cc9a39fc14040c89715e5d953c6c63938acf2cf5071ef5bcdc8b5338aca23ac"),
    "LocalTest.Rare": (
        "082a2257c47660cadedd9da1364770de608edbd534dbb14cbf5841864a8d725e",
        "0f11c52f945c63f97baad0aad47d4484dd850ca5bf41efa3679c948a90fda0b4"),
    "LocalTest.Boundary": (
        "0058c58db19f795e552bba386da4dad201939fe06e3dc6684d8f196436772e89",
        "7bb933138dd15b955b5a21ec2e900008861ac161997fd5f786358c364782f3fa"),
    "LocalTest.Geometry": (
        "b438156abe7b9559ee10bd4fa307c9a67fda09296f0266c2c6bd7cca7113e68f",
        "cb2ed04e5bda5ab905a0735121df5018f2395b83cdd110bde840007739f102e7"),
    "LocalTest.Tree": (
        "2dfeb7066b8a56d45f640ee6359770f784c8cc344b3dc2613c77febe20cfc93e",
        "bb3051a6363a0a3ad580e8b5074bcee7c76830d182815e3a4b61a72873e07885"),
    "LocalTest.Metric": (
        "06f51fe1d0e6d0d4fd3cd7dfa6866571c2c3b60515b4cb68b8ab12305b2a0b48",
        "d36ec2da76ac63612a6bfbae3c6bff1cd0c5f31e5e8318b2105bc4c783b42eb3"),
    "LocalTest.Finite": (
        "c530cb5d4b5ac566dae9f6eed1a73f7da076a96c2522dca2abc8fc2c0e1da302",
        "7f4fcf29309b1795f81555b10a3f90b1d2842d282e364324957e192e1970f007"),
    "LocalTest.Observation": (
        "f2fe5f1dff0a7fabae48fff51f7bf89692dfb90609c27d683fd5a4c73767f5ef",
        "985dd58588fed426a53f6979aa3d9326d2e0c4cacb1e6841227545ee4ab51e68"),
    "LocalTest.Main": (
        "c0c26ee378c2023553554f8d117f4a1d30fb07aa2fdeff17747874a23482c100",
        "2db789e32599c0247faea1ed5fc4cf624d6e355530c8c4f42e75eeddf5062685"),
    "ReadingLimits": (
        "6df0bd34bcd5ac99d256355dc2d465b82bb1645e06d85ae52178e35e4bbaea60",
        "9b0be9b37e9c53c3d89d2070e2ea7d86d526785a6655c5713b9d5fe8e4254e36"),
    "CostComparison": (
        "7728aa3aff0614bd6b8b7591b91d44628360724a93a8018fbe33ed1f4251f389",
        "5e38a851598bdd0180c953c34d66b33c50cdee469b491ec6118a210b75e66fb2"),
    "OneStepDecoding": (
        "f5de39eb6055027c67c4efe9fc408fe0e29a1a203973089da7c55b9742fd8de7",
        "dc8232ea3398f4b64f42fe0fa72fe5d4888e35bb09154aa5ffea285306dfd705"),
    "IndependentLetters": (
        "4b21359c2d652aba1a5cd097f3f28f6c380323a84458156cb4b459c0f262aaf9",
        "6c6e60a6f1c0bbde30b16a6326fb9fd140b939c2ac79535ad6375bb8eef8cf3b"),
    "RelativeDecoding": (
        "61c3ca7151a3b279f1618e90d6b654e4a26bbd2d6b1003d81cc16f04b6becfb9",
        "5136e84b8e10c55d727e3d99b086357396f244b0e7f3076156117e7e3691dcc1"),
    "PosteriorUpdates": (
        "8c2b74d619f04a79306df32d37c4a5978892c7e4f467ba785402900899b6fb1a",
        "0e24a7b55336d65b2a0585afd41e89c2590902230a36b1719e4e8980506e365d"),
    "WordRates": (
        "e16c54e93a974858ffd120bd243aa01badf2bb7c84d61f205f1b2525e0127ce8",
        "d7bf924c1cb21c2e0a5bc885a62028e0f10460b39b22114a491cf5fa4aa8406c"),
    "ConditionalPairs": (
        "aaea59bced340a39ca51e39f5379cce5ba5d3292b9d324cbe55418c409395842",
        "0f16bb7721087fded0bc0675e02f2ca3ef0cb15187528cc89a92da492e004005"),
    "SharedMotion": (
        "b1e610d19a10712d0c52b002c95c453bc8e2c7e2e91ce3bf5d5f6879a87129d7",
        "516bd13b1d71d528b228789e45c7e0a1c8eccb97046fa797a4598a65f2b63392"),
    "BinaryExperiments": (
        "e5fd04a8adab85829913753aaf8280b86923bb849cd3ac9dc0ec2784f5f88ac3",
        "d5cff0574f819ce5f7124db83c8bbf41ed7b16a6f23f706b8d945fae6f014d89"),
    "LossyObservations": (
        "ec13b6013222baadb64ca282fc4ed8487ae5ad65e913d29845f40e3936fb872c",
        "dcd332fbcc5630eb6f25a83ffacc716247d79dc487130f58353477238a0eee11"),
    "ProductRates": (
        "57b0a071b05aef6648cfc911f841b7e725cf20aea5f9e9956d223d874c92aae9",
        "9e021c43975e9c804abed0b4286de9298882fb59dc8038d89e8dcca691d210dc"),
    "ReadableTests": (
        "81d2190f30a2ea4f473d0c41776917364d7ce78a163c1867c609cd483c11d4bd",
        "a2d7df9ae8ef1f2e90aabfa3b693afea1505e77036febad768854b0c5cee09d8"),
    "LateObservations": (
        "da3b27e90e9989976c484bc4d266b2e52d78928185a929e5b5f4c5bae1e33bdc",
        "222662168845eb4bc18d4b679e5310917d62f28b9b405e71489917fc3d467490"),
    "TailInformation": (
        "28a899c2417c21d5174254f551f32f716903c8149fd219a065d55e88241bf163",
        "c568fcfa1664adb71b983237b36113944db1d5730969f82928f9fcb0249046cf"),
    "ProductContraction": (
        "64f92f5f1a6014627134ac3f094c82ee0c7b3ddd3ea8660d0af329d10ee91761",
        "7c2fc31b693b571537dad01fb461cddfb5cadb079fbc77efab7a186e193786fa"),
    "BoundaryCriteria": (
        "1bc832a73d53d9c25aac91c95f66a37a9b420f0845348b821a72b41e5c2cb5b5",
        "8d9e9b7f80a43b16bb59cf2b5e16ef40263c2e288f2fc682889d71dbdce1ef1b"),
    "ConditionalEntropy": (
        "a5c8c1d896ea1a3eca336fa644649ef90417c3e02ce5dc732269e5f709f5038b",
        "6de1ecc5abdb75e9db39033936561d4eb87f8db4d52caca50661be177432a9a6"),
    "Masked.Divergence": (
        "a352a3d8cdd31eae244d4e8998b1946c7fd748f8a71a293ec688b7efebe9d1d0",
        "4390cf5e9d0ab82b3a126651d96530127cda93216f4c2c0327e890afc2f8a7ab"),
    "DivergenceProbes": (
        "c8fa156705a0438de121483e626ec3e5e4b843d9fb158da844728188422a4496",
        "5565c3fad97acee8217b218e70045f1bf3c52c1e21ab7e30cf49d49e2031bcbe"),
    "Masked.Cells": (
        "891594be817e3bfd04f44f4acece34d420b7fcd202c7a5c9dea7bf43f7f2b612",
        "f4c08bd8ae2edea2fbf256edf5346b50bbfc1ab29b4172839f21d3b0547ced65"),
    "Strict.AtomTest": (
        "7d6518b5e24051398662b3f59769935b7c7925a2e277e493f0a07a767084bd98",
        "5e5031dde259e9fdb5d5eed4ec2717c1b96f2d223b6906e79bfdc7ce9ab722a1"),
    "Strict.Annuli": (
        "c2edefc0b9a48f55c91e21011d34cd742adb39e1e83835f073e87b147e6a35d6",
        "fd7546bb5ad12b0106015abd14c7423d5ee8078038b6976e5802c29ebb99c02a"),
    "BranchInformation": (
        "193d0750a7cdc1e2fe4a04acc4dafd96f0712005f17b498310eeb66fde09c6d7",
        "9d53457655b1d8dfa0df8723f681fd1e02a55b18b7eb011195bd05aaf2c8ae46"),
    "ObservationChannel": (
        "63165e50327a87f9931fc6783c69cb08326a78df8c3c67425ee916d0747a10f5",
        "4845f75313d01b042fda5142849af4517d7609b8242381f1393df24f5d3eb4da"),
    "ObservationFuture": (
        "0d49c2ef70b0a9a1d4f40b99ca7ead2a82d8dc21b3f46d0ab3e491faf89aaa54",
        "a4c81ba015527b1ab52cfbc550834eebace65bf15b4306c5b25f2ee829ac85ba"),
    "ObservationLocal": (
        "c88d3b1bb1c11e481b7c49e0f265e9eaadd641be8449ebb430af36d94c1f4946",
        "7bf26231c414412a27faba046aeadca44ea69081c3238fe6161ea67411690421"),
    "Strict.Exhaustion": (
        "86ef086af32540fd46acd5d70e318ca697eb6ca8934c3c7db6e8da57f64457fc",
        "71ff78b151c363b24d9f9ce18ec338427e7c5f8c9993eed0e07f91b75b70314e"),
    "ResidualTests": (
        "9ddf695707a25a51eec9cd7150c217111d92a5acb3fcd41b9455d2a1ac677762",
        "5b432771eb063ff211c07b9234f08d0f4540c8c0c8d5a5386c768d3b7dc8f018"),
    "WalkInformation": (
        "eb310233bc03147db1c16af487c128cc30e6d1b90e148c6ea15f8fe370dca13d",
        "d1cc3b2970e41ebd3bbc0fb3c4ccf676994594b919330ff4366b6c318dd73b20"),
    "FibreComparison": (
        "ff17af98d252b774ba137bfb756730cbbe32f422945791edd775d99def64aab2",
        "35ccb104f3c17555b1a22f23244b27ca230a158c9a6c9149e864f65025a0c6b5"),
    "MaskReferences": (
        "c61cd238286ec1848b72129229697cd3a973f37eb89741a6486798d5e0eec1ee",
        "233885a957b34a828e8633bdea7c617b03b1f92fb7ca17b4cd727a28dc4262c3"),
    "MaskedProducts": (
        "2e937914369808867179de2435ecb62c160967c12703ebd2803cd6cfa915a19b",
        "8e4f0193556f89586ad02f6043d270d5f46ff6b3f0e08ad8c1a2707da4e8971d"),
    "Strict.Boundary": (
        "52804c83e95f4efb1d8e1b53bafec813a138d182bd8ec129dcdf8eae5b9e690e",
        "7b70ae31744b0c44fee2fcb8dff6499c71549a61c8a02a27aedad4123ab23523"),
    "ObservationPrefix": (
        "a97e671151424ceefcae1ed007e74386eb52682e184e1bf059ee263076bac1ab",
        "0a2e6d97718ec54670620f7434982cc53969f4f86c05386c38bf783e60cf8811"),
    "ObservationSlices": (
        "20f6096a07fac558f35cf117d0dff060d80f77d011389b43810411770b34697f",
        "60bbd4d5d626fc92d790b560a1a3a2046b32a17621b1e9fffda6f52224df6ab1"),
    "ObservationStopping": (
        "7033022994cf98eaef206c8e27c24c94cbe1c7087c73369a741911ac92e2c799",
        "5dcf8fe96273cfa384c8a3c0b47e45d48f57e2199394c8f5ff46c697a603d0a8"),
    "ObservationAttach": (
        "9fce39b62f5f38a10269e8ea99f80ae921058fcf77c88aa095d58cb79c223e78",
        "35df9c399cb6829caea63c3b921c65e7c3ae43a352393d879020811533bf8244"),
    "ObservationPrice": (
        "c3baa827c30e21a2f3ced1cb60fde12d3f4c36c4d3187ed25144cff4f710be82",
        "3e7af3e96190a9dd234b73a9161a04ac6e2d5155aa0fef0f9c78783574e0b24f"),
    "ObservationStep": (
        "6957c308bf72bcfbd308f703fbb8ad3e5d6e3cc08c5649a2e61481b4447b77d2",
        "9438885a2741d31551c14f789210fc4a1eea2718829e7adfb57b7facd6c54bbb"),
    "ObservationActual": (
        "6bc798897f87877cfdc7c17025b2765e954d38c89c95fbb49965b7cbad80df65",
        "f4dff9b256a4551cf1505cbad10435156129aaa4115573282b81e9d7fb2bbd95"),
    "ObservationRecord": (
        "0f3f732b2ce04dd856e0ea9d082aa6df87f3b0367d27d490b1d107f9af88cc90",
        "09f4696ba91fe9c875137334bdaa257dcfa578df135cde225ea1bfb5d916b724"),
    "ObservationReport": (
        "e0c9202850a708b783e4952fcb6cf67024829ea97a3a3cd15b3941932dd6e83c",
        "f2a49b5f5ccc99ec4d1580ec6bc055a1ac0e26fafee9a5ceb779f48b932e1e43"),
    "Masked.Accounts": (
        "b270af2684876eff0ea1251d0439e190785127dd9a7817f26d220491d00b59f0",
        "47eeb0e7b52bd272ebb1dce05408bea8bf3684e05f2c58063f046408c20438da"),
    "ObservationEssential": (
        "ccb9a113784c757c3c8bac0a1ca8d0874eafa48fd9d98be48251f58fef497f9d",
        "3620e53ddf7f383530f2ff71b4a3256489db69a46db65270bf0397610a82d2f6"),
    "ObservationWindow": (
        "c485e5e79e70b6ff25a7de3bbdcc7f3bfc9f57657a64d0ad4478b838b3deff69",
        "04b977d3c67bb4a3905db4478add656bf42f92ebe95079bf3acc1e186f2d8f1f"),
    "Masked.Bounds": (
        "dd9479dace211dcf1ae9b1b0d6985a9a6ff87f551cd1f19374a3fb38c81c9554",
        "c4fe74a226685ad9c4f98e8c685ffc9a637ac0a2dfb52532b8dc62883ea9374b"),
    "Masked.Tiers": (
        "3b5fdff8a4292bb1913116361fa75957cfc2b245c14f6172a7e2fad0c2df14bc",
        "12b87a3dcdd2a726fb4f579d348b0b107655aa3de93c17fa74bf58e232383bfc"),
    "Masked.Precision": (
        "9cbd88a59acc92af0128f2a4741229c257d8d2f294be2a579dfbb1c268046a04",
        "c6373837db57c1f29dcf5732775bfc118a4b8cbd0c5c633cfbcc84f2cdc03a74"),
    "Masked.Charts": (
        "2cd6687996b4fc65a880b73f335993300606137febd862e64cdcd7945ed2354a",
        "9c10fdd9330ed397fd5b5da2c5e4bb19642d3fbee735e737d2466e3286556d47"),
    "Masked.Products": (
        "ce38d642186711c48016aaa3ee147e3665b7b2ff580ea1ba2977ec7fe7672f98",
        "f8eb59d934f8d2db5b2b4d365ec222a1ab25d6ea6a066d1977aea071bc65e659"),
    "Masked.Cube": (
        "96a04da636dca52ab6c1455b413a80b6816fc10ab31ef09e6a0f86848d5dbee7",
        "cea2e9236100d77776c38dffb825eddb16291cbc64a65a6dc1a4d602231c71f1"),
    "Masked.Main": (
        "83d994e9bf72e770633aa0b79a7c0eab75a83136c77155dd3997cca6ea6c0a3a",
        "133c65d8b700ac3b1b144026407763417dfbaef7201bc1a320325aeb11ddaf83"),
    "Masked.Prefix": (
        "bfe37c8a3dacda7522769df18161a8a5e0ced360db44a7f4b1807b509b4fbd21",
        "4cb176c537f02d4eb202cdd3a9e548d71beb20b143b566ea8d850c6d12573673"),
    "Coded.Dual": (
        "97e6caaccf62d80557705da916cdbba6c669f5e5d41f8a8b052b666d5e84a098",
        "961151d204c9645472f49575acd5ee8cb8fd5c8c4677e9d6de8549ffa007fd13"),
    "Coded.Forecast": (
        "6781cd64918907d5d4271915073a32f39c47c9be17d06539db027a5caaf14c95",
        "b99b9111285e49d8c0baf0b4427caafc87f2ad4283d974a5d7434be687079633"),
    "Coded.Sequential": (
        "b1e876285dff255c07af36bab6cc80ce7bd6e654eb1c2db093b1039b96080670",
        "dbdc4743924e17289b2fcd7def3c694cd5850c3cbae39e1265ef518bb61279d6"),
    "Coded.Prior": (
        "ab0148b46cfe5f97d05eebee23ba6e75694ad98bca0815169e5f579bb60ac797",
        "6c83f6643eb4baba8ef545b4fc9d030b87b4c3c28e713a0ff3bc3898982b8b20"),
    "Coded.Lists": (
        "711f9adb05e54d5ef5e9eb6fa256692359b3d54960a8416328d70ebd7f5ce297",
        "92a159c7a033838b9d8b882679cd951bc00bd02439ca3a868420acdfe8ec71fc"),
    "Coded.Charts": (
        "6fabfca0e040a87509dc41a8c5a8400bdd3da3b3cfc5366dee7493cf54475f02",
        "05278d23d66bf5ae939f379b0ce9dbc0c6f284243e4185e7ae0a01d14dcb6e4c"),
    "Atlas.Relative": (
        "1662b91772403a8115deae6ddcdcc58d0477000da97e355a6014efbc987a6bc1",
        "db7f8fb8240fd4806aae3eee0251971e3943e9361cad7dce1cfdb4b3313f3bf3"),
    "Atlas.Counting": (
        "3d22b2c4d8b0d74fe45331fe379807bf331a4a61bd80080608a9ee566c13edc9",
        "36038b40e52ebba2981c64c8efb78426732190c09cdddf465f316d402e29fc6a"),
    "Atlas.Prices": (
        "d323fb6decfbf73ace0b6a7389220f32cc5834886671fb9046e7bb92086c59b8",
        "743d3f4cca4d05ad517d665a9bccbbf0c5b121ede79803987223b1e1191ff369"),
    "Atlas.Annuli": (
        "6d0db45823fee0c1ec2264c4f6d0961ea9b0e4d1766ba36136bd155fb8be2480",
        "0ae353d91b2051288ed700a5ae614f487ae1ed0efa5e9f4c0a82b4c6741ac7a0"),
    "Atlas.Resampling": (
        "b1f702c72c645d08e1dae5e994754021c744d1bdb8578fcc57c84f6d54f97833",
        "2617d040a553c150bbb8e5ccf70af95fd99fd204ae0cfe089bec85fa9c86af12"),
    "Atlas.Prediction": (
        "39c23fb452fe3871b482ac2c8b821754cccc2d89577d42bee2d34b0edba91431",
        "6fae681100dcc488a9c5630503b1bad16d3b2b68793b9b08e623083131aa97ee"),
    "Atlas.Recovery": (
        "213895f2f9630ad2ac804694a48d599c98a60182db82cc8ca3adf16838e4b46e",
        "0a58f55428920d379343c241d0ee0a71e46cc3b17d7c8cc45978c2eed2b351b6"),
    "Atlas.Spanning": (
        "6483ac490d8f7a29e855057bc0c3086e3e4904b32552c20ce97cfe9f12e92718",
        "7c6a96d23546f77775c4c3d7d5a9d18041c846a43b5f0515159b699cd90a93c7"),
    "Atlas.Pivot": (
        "5a9d15c20b773c81e42f651160363ae3237178a1355d03f45d1e13ac34fef48a",
        "6ffed0c4d3dd0751b9446e647f1e18b3eaa69e2d4c60c51c5e64ee9c5c2ff15b"),
    "Atlas.Projective": (
        "6ee1c23411dbe0f95300ce7599898f0ed833d132bbcca8d387d19193cedba4de",
        "382972547ed0c2222283156da2d07201de582e1cbf16cb4f4be08ca221db8537"),
    "Atlas.Exterior": (
        "e8fa6fd9ee951d795ac0ebbd7989428754eef6b4b5cf018f5d3a1be4a25bdebd",
        "3435d66dcc8334d007cb9986a1cb25b3240a1e493cbd633dc96c8df05b12671d"),
    "Typical.Tail": (
        "37503af2fa662c144311be98a651229e551ec62f68dfeeceb7c399b4012ef5bb",
        "ff5aa0fe995354e13654987353d4a3fc04f6f3f2b4542b9ddaa03a51ae906051"),
    "Typical.Repair": (
        "0e8e4369c0e3ce615b8db5fc58872fc247cdc8bdb047eafa9e6d8ad6c543114b",
        "2241128cb5d8d9b9f4d6b05c6a51c73170fcf011a088161938e1781b256ad1ff"),
    "Typical.Recovery": (
        "24b8631ab8e0538b57a065e8cdd21dd6bc7c03e90e3e67c1bfb083a9db756779",
        "0df6b9ab0df7c24e7202a9a8eb9bd986cdacb2b51496f5b6d63c48a647abb93d"),
    "Typical.Events": (
        "3c7ec16a4d9899333ba8b98ae9d10035b4d2f0dd4a642d28e717eaa7916f363a",
        "7292da9f886b5bcc269a5d533afe7871f1093d93b5c7e030bdf83c65b2a77127"),
    "Typical.Columns": (
        "beeb842a2c13f29a04733aeaad9bb4b921c89315fabffb8bbf65f5262d947eff",
        "82c789e20a39edccecf2135342c47df709750e4317d22801661161b443062ea1"),
    "Typical.Transverse": (
        "3fa571308c21d2c4c7428daff6708f2ff71e6e52a0d32a6f1f34e9ae2c299460",
        "7e272d504ef81e821d08aa281248f8047fe9a6ec3b81fa28b2a7db506efdc635"),
    "Typical.Minors": (
        "3a0e710e44150fc4e0bf5e954184dca04bb6ada2c22b8fb631beb39106c1025b",
        "ba0e1667d30336de2d35fb55be6c011f800d0d0927e481ad52ca13963bb3901f"),
    "Typical.Frames": (
        "fa4e089b654b621f6f0f97c284aebf1251ab480ea8255cbfeca20ad5cdca6117",
        "089f0fbb68ca690f5a1994f5b84d6ed970ded80ab1bbf31dc431faf25f25c7fc"),
    "Typical.Tight": (
        "1a3ad20e25d77c868f1c04bf11b2902a91ba5cb9afb85bdd5e9928a6e1b8d793",
        "8713bd13788554aedf662360321414a1c680536dcad93e35bbd45993a0b2e567"),
    "Typical.Steps": (
        "04eafad32b348bece4c113c17d3d6700d343b4f05e05eba10b13b89f24d8bdcc",
        "6aaf2235b10a874336d401e588829dc4e6cefa07c96b71090a77e858e0c6b0e9"),
    "Typical.Cases": (
        "0742aa3c3f1e7cc7f9bd292a63a9355cd4c96a1b4541f665ceb5a9e185ba6c35",
        "6270922af6567ec9d8c9fec6a4b96881ab30921bf1e45cf77eccfde70618cd65"),
    "Descent.Information": (
        "c80d93b6c079d70922ba3bd60c6c1e0a58191050ba5cd201ea200d8bb38058ee",
        "36e2ea89f203f2191e463b75f7dddbd9d3806017189cec7ed76405c773ae1e5e"),
    "Descent.Paths": (
        "05683c49e89e11569b63a3d1da64441b829b5728d932b66c5d3c9f655f038815",
        "1bac03977ad27d76a3e7890f8f5924ac44eff3a572e83e68c0b2f78d1b736e54"),
    "Descent.Experiments": (
        "d442997495ca616a459cb79d23dd5c8c3f06663c12ec136394cd4d7e516eb618",
        "770c2dcca8c0d9d22fdd5b3e0b5d4596c660ffa1fd662bcf3338b69d91a3f8ff"),
    "Descent.Tests": (
        "ab5c9d23cc1687cc0e499d210a72b884a4a3dc5a1bd800355b2c6c45e20bc292",
        "d893e4da7794e40febd876412429274d503cfb3f0302043fa18798f664f46d43"),
    "Descent.Images": (
        "25b17816e18cd470d50097594496f41204baacf2dc3177fd9a8df59c37a7bfec",
        "b80b62183017a3ac6ef2419ff6049029447dd001e86169babb979a97e9533922"),
    "Descent.Frames": (
        "a30864e2841d4890f07254dfc2a3d1dcbcc6cd26c3eaf53bf9575f775039af09",
        "99d1d9553192b9adc1083fbb486dd7f94f5a325b5b77155b5b62515ab7321a97"),
    "Descent.Recovery": (
        "b5f5e848e9b74b665ae0c6e06f059021f278210a56c455bae65c368bf33735cf",
        "d6d29fb1ff94acdf0886e09e2691522fa0d1d8ee6c761cf22661d7c47ae77bc8"),
    "Descent.Windows": (
        "cec42a43c30736a703d9bc7c73630eee19971287343a4433be8ccfb81df07e8e",
        "e7950d7029791bae0de1507a8f38fb37034f695e44a1d556b092af55a6e26bbf"),
    "Descent.Radii": (
        "b82fd67d16e4f305cf772608b5c2291811c9a8b941e9d638678eedfa10643801",
        "781473a1a025f059a22176644a83049b34b75f47fe70420618cb0f8f2e1ac2fd"),
    "Descent.Local": (
        "5423a59362300af10125e67814c4066478d74e445fa2cbd9358838698bc36392",
        "acafe888aa3d96304b369aabee2ceeefb7a9c78f0f216b6752f2912eb079acf1"),
    "Sensitivity.Blocks": (
        "19202574f34c5ccf0c4be53d92304193c2e7c259d68feb92f45b8313292cb83f",
        "1b246af4be783aeb504ceaee60eb79bd3a8579da50fc08c1f685f4bbdec892b3"),
    "Sensitivity.Grid": (
        "32c64021d4401571d9a9db835fb2d01b61a251e4ff61d7d4c74d859c23e49114",
        "8336ec737db3e8b769af570e2cafc0561a4d5cd91be63eb68b3b584d0d2d3c3a"),
    "Sensitivity.Sensitivity": (
        "97d1c6e2e17d1c7a770ba012aa5c165df956d96c2a0f3b2ed33e7c87dd144359",
        "8f5cdf1e3e51257d4084ae900c18f346cee908eaa52ce4b828cc86d284a15893"),
    "Sensitivity.Profile": (
        "53d390c6b87d59cb63076d19e39563cd512a474631ede7db77ce72a99ab4aacf",
        "278f287754322ef8e44c1020a3064897c36fdbcfcaed5541fb0e720a3708fb5c"),
    "Sensitivity.Excision": (
        "0ea1da9df345dc5a81b75795d1bcec5025f83e46c1d71aaac4fa539f57c5f7d9",
        "d0ef280478e0299696913edc0080701024766d273dc310651a8b8e99e340b3cd"),
    "Sensitivity.Reports": (
        "25a66a29a3f0bc2da4b2ed5f6d08dfcdcfd0780b3f625a916e3e7d15e0130707",
        "1782b0b655f506035f838ac660b1d1bba78218727ae832b60a28b227ef1a32d3"),
    "Sensitivity.Reference": (
        "0d892b586471f2ff364c2703d1577d07f072031841d9f4ab444023472374e9be",
        "1792feceb8908c79c4124846d16d7710468dc98618ffc58465e1bbc391242bcc"),
    "Sensitivity.Forecast": (
        "2f4edcca54ba84caa3788e60c0af967fd7c818b293ef2235f8925d0adc55e656",
        "2433a190645f882662880a00f030d23d7ccafa798793b8741692ede6e745be2f"),
    "Sensitivity.Average": (
        "27adbc2f7fae1c592b8a69d31546f4b7ad8cbd07b82788f07a2a0950b0f75365",
        "6a1292e2cc0b98dcdedd51847f454043beeba16f18aa444f9b0928aa56de7913"),
    "Sensitivity.Debit": (
        "b332e1036bb5cca90da8e6e560fda61ca0530492b1b441bcbdc10072ceab1b61",
        "a9e757988da39301be087787a509522989f5c5eb529e00968b7b24055a072679"),
    "Sensitivity.Upper": (
        "3acb5a18c58be6ab324691d4839052ca1a19abc044911334f21ae01f13795e65",
        "9c3e8ab8743749c01d352954d3bb1c65822612e592ff9854a76c4fe5edffe0d9"),
    "Sensitivity.Recovery": (
        "8c819e324564cec207a13abcac53719eb0eb8bb0c0f3439966330b81be289dfc",
        "9711fe173719033a37d1afd5edd384c0a6710fbd31edb012c85729eac13db423"),
    "Infinity.Increment": (
        "715ad06aa52eb5fbbadc12c5e763869a09501d90e6dfbf0318ba68019c965aac",
        "47f4fe3f282b62efb07b90288fa55c4d9cab2bf60265362ab72af35aef8ec4b6"),
    "Infinity.Contraction": (
        "6ac3469e9e90794f8c3e068d1aaafa15320b0f273b95259253f5323e5cbcc8eb",
        "9052d08ce4658150418005645706ecf87a61ee50c06989acc1789d304626c4f3"),
    "Infinity.Projection": (
        "d9072d791912e16b263fceef6af493bcd45caf7ab2f6b3212d39af70c09f9a65",
        "e2b6e0de542b6749062d794ef41142c7465fa0f0aa82fd96953ad31d0487100b"),
    "Infinity.Affine": (
        "79da214ad4f84b128402e77a79be1ddea5794b7c9ee564fed2c2c77632e2cb63",
        "21d6d828217ba5b414e3104c1b798526916ea0e26105620a7796a488a88f7bc6"),
    "Infinity.Centre": (
        "c077313a76919b7b5bf2c3a8b73d7a46680ed11813f619f8dfe68288c6a94ad8",
        "6007789f71929fe269a3594fcee43700c55645802cc87f5f706964eda16dab28"),
    "Infinity.Retraction": (
        "9ea18cc1a2c1de14da77ee32795e0c620e1bf10d2ae2a3dbf5a21d89b2d456f9",
        "af141f92822f7556430bbb69f0560349894172da8a8c7fc73033a039a937dbd7"),
    "Infinity.Indices": (
        "88330a7b5841df48b83e06cb1174d9788d753250990365a4a9e9515d272bda45",
        "4b33226d2449c0dc3464839b44a751f4e2309a6dc50f5ce33ddc4c04949e9901"),
    "Infinity.Factors": (
        "c733de492dfdc1ff897c93ec294aa7dac7d7e0fe26b7025f20d82f3194407247",
        "5819af5895e56f2ae02360811c2aa567a2348939b2943639cd97d20179515337"),
    "Infinity.Frames": (
        "bc41ba7e1a04a8a076884ae407ae5664721a96e0b416c255c9f453f739d70f9e",
        "2823e9bdfe6dcf2f21e9747a6d87d59df28ee956f2b895c845dfe28e7b6f9b29"),
    "Infinity.Bridge": (
        "496bafaf8e59e1c59a8b288cfb7d3f2baada03e758dca73f3b74ffe866cf23e3",
        "1dec704e53d220132b4a563381d22ea19d290aca4827561538076683b934c64c"),
    "Infinity.Density": (
        "8331bd4cf491582be7d4d43e4b5f1db3307fbf9a65bf4259cd65d9ec89e54328",
        "1d154c2e7e9e897cf43ddbd71f80583ad3509567ffffca2718a0b43e74aa8687"),
    "Infinity.Applications": (
        "a4886178cad0768f62113efc8868236c7c63303f11deae71f9e8f989d3028458",
        "08398a79ba0e98c885ba3e4e7286805011e4cd516daa5576fd7f040e5857db23"),
    "CutRecovery.Sampling": (
        "9ba9c88b8dca09fdcb6971b8c0f02d06371cf63676b53bf97cbab7a63a426d17",
        "d3891433ea501a4d4c815f99ddd7075c96220bf451eced1cb8e7d75bf8846ad9"),
    "CutRecovery.Strips": (
        "9508d4926704f989d9e15a47ca0fcff6865c305b2bfa656c2dcf4af068f43567",
        "eaf31b21679a3569a9673b9ae4e7b0fe1450c159996fa6631f37fa3c199d3f97"),
    "CutRecovery.Coordinates": (
        "6aa1b3e02f4ff7c7af009a04ef0c1f6424573f39e93b27f263d3e66c57feae2b",
        "79394cfe3bfa1bb9a326dc021b834af6c57e92aa9f1e9bcffc1232a8be1841fe"),
    "CutRecovery.Propagation": (
        "0bf5bad89f9490e2095de08eda45c33312a4d170f7b0f0a84eb7d9a095c18d72",
        "1c87d233d9bb8b7019e39737e8d56b0ef29765c715cfa263e48ed293d252cd9c"),
    "CutRecovery.Products": (
        "58165a4f953f8022d94d657462d160482b6edcf33fce5371fbfe00a3373d301c",
        "60160c6eb237e06f4d1a0dccf3fc7276c6b424a2f144b38fc7fda9ba8a2a1f99"),
    "CutRecovery.Borders": (
        "c780fa07e23f07fbdfaefa4b6ad22bfe2ad1651a620328661db751a13930f5db",
        "9d231e6cea55fe2494104b4f241b92e55475896713b07d7d34b3d89b028245a3"),
    "CutRecovery.Words": (
        "6cb52f4d717718d4c276a1be59fb282cba51bc36b2bc9ed230affb126fade91f",
        "754f4977246dccde1f0287f2dc78b428db9a0b2badc22b4e5581d15bb769464d"),
    "CutRecovery.Frames": (
        "1ad3ab7ca5e5b087b716539deef14a8032f1c849c9a389a7cf7d83c57d65f4fe",
        "881969ed2b4465435a6a784b18fa4e53e960b098ce06eac78e0032a7fb4c7823"),
    "CutRecovery.Point": (
        "91a18d65b9a1494ce005f0a5f627f472009633b4d47bac726cc16182857df8eb",
        "75b0e5d3c1ef73e3c2af1ada63ff55d02b7021550349d64163dd22d6155bcf46"),
    "FirstCut.Sampling": (
        "b5a017f807f0c4a7764af0081d0bebd77dfa4954112919b54b9626fd50142765",
        "01e6f3eb69c5f73a57a84cf8a47a3dc4c4927f453c85c861b355a85467089dae"),
    "FirstCut.Geometry": (
        "ef0b12e4faf47c0c6562f58ab21005bec36c3b43fa6c764cd9e26b2ebb72e63f",
        "3ddc625726a9d1451c51137a6c00826322a1f8f1cb742d2b24460392a3d33ffe"),
    "FirstCut.Models": (
        "7cc895452db83de8633be403b9409044138bb9410831ec45cb6b6487db83b528",
        "b7945b1e62716d8a1ec3ad8491bdec071b57de46f4949650f9d1a7d9c2e67c4a"),
    "FirstCut.Bound": (
        "b14f25bf15922594a6c9e06dac484ecb65b426920eaace000e1140ba651bb2a9",
        "254d83874b137598b61f9eeeca6db05167cca4c3dbc6b2015543879e43b9e238"),
    "FirstCut.Rates": (
        "d4bc98ad665b5a8a87dcde48c43a4d6a0f807a6169107a1a23f82f420dbaf636",
        "8038afd581dd6fc2fc1e15cab205890174ec5eee6f5a94639416fb9e3fb06da2"),
    "FirstCut.Grid": (
        "096cc77c72c446d2f7b7d3e5f5bef61ee4a96787dd6fe4bac23b1d19801361d3",
        "8a7e14a5401913d1e639aaf6310945f0b525e64028cfe05b5eadda6e50220539"),
    "FirstCut.Charts": (
        "33a3748af4f5c948dd0147721a95e5e5e8ebb4ee819bd20187a6ac85e8db0483",
        "c85c95a4821706d822bfcc3df4d03855a80ee1db23cec8b0a762f254fe59db9e"),
    "FirstCut.Tests": (
        "2b639980f34717337766478ab410ba247b4e6a89d68e938b6fefcd7182173a86",
        "d558f6a7415f6a4d41649f5c03ca71e59389b86d80383314342b2e7a77278fcd"),
    "FirstCut.Endpoint": (
        "3b528302288daef377d6efd02c86c097c6fb08d9e66f3eaca7ae0be0220c2a75",
        "c2c573ca0a2a2fab294ae348c019f8e51fb361617f157a7e90026aa7b4bdb89e"),
    "Directions.Trees": (
        "c78d4956a5f64555cd700e5cc598e8a20e319e460b61fb626c3a22f94870382a",
        "3e6b3aeef5ef788a64b40bd062d0030d8683c77a0b401e7bb98e77491b5a3895"),
    "Directions.Families": (
        "c77bfc41d65dcb6bcfde2dc6a86af1a6a8e4eb0117a9c1b8a1b4e239b8edccd6",
        "1395ad246bb4d2689b474b6046650a378fa9dc3a071cd4837d087f9dafa2e1b3"),
    "Directions.Equilibrium": (
        "b2961cc62f004551347c2a5c931c2eaf85a060546af3e81b8f6dd04324209c9c",
        "60d3f7bf9da5a18d976c9ab4b6abd81d639155061ed312c25e58fd8830ab1c16"),
    "Directions.Codes": (
        "fdeebd84ea5a14496b29192ed1123fbc7c92249429aaaa6faaac7dda8a2d6229",
        "300fc3a54895abab2c29ef04f68be73347fe0b90e49dd37bd6e8caa686f71fd5"),
    "Directions.Increments": (
        "e4087b3c267d9df9dd95d25f70539b0056495d472a0c9e19646371f9c9f7bab0",
        "eb51204a4f6d60efa69570da6fd53443218d234906e1e5501c6c4f6909342fba"),
    "Directions.Selection": (
        "6b6c01b87ebd5c465cadf0e72a4c070fbfe294d97f4e7740d1d607438f5b1cfb",
        "cd62505d4af4e5499830acab0e10beb1f7be90ce61721e12615c1c922d40d305"),
    "Directions.Cubes": (
        "f9f51d0d675ee43413b2392aeaeb79b995a39a91927135586d59d3b702a6fb4c",
        "ef4d7af8ac721e1904bccb5e36843a025c14946988dae1e818cca7224f85d0ba"),
    "Directions.Savings": (
        "45d330e2cb433706ff0fb6755fb990cfcb0edfd1cfdb444203f11a25a898d361",
        "933054c288e31c9193b827fa6e3dcf6028d92e2f84849f81fc72d0bb7248bad6"),
    "Directions.Coupling": (
        "121b6751a7129b68f5381aa76dd6cbf7a648c9a188029cfc218afee5dfdc34d9",
        "35da78e8e3cf9418346f56224d02e02f305c80145eb8d316f9d4a52bcc755fd3"),
    "Directions.Affine": (
        "c26a6a2c8b92fa4ea0342e168c6a9ca90fedef6f4b2b763d18938970dea64ae4",
        "8270cbad3421bf339722ebfc6fcf025370ae14bf2d7927d2f3b6baa7029aee5b"),
    "Radial.Pulse": (
        "11368c855d435172f03ad67e9bf3ca3beb0ba1303bec329a4c7a95e9ca35d533",
        "23af4eab7278dd5f704e99d33bc786286937defeb9da6b21817143be31b22c58"),
    "Radial.Intervals": (
        "c81a752254659d91f5425d9fde2468e51577bf378695fac9759d1feb604f6626",
        "2fdbb7a946efebd09bda5501c6a2017db0dde15998f05ee4493e5525d2cdaf8f"),
    "Radial.Affine": (
        "09bae22915aa6b440850650b51f73a1dfc19df794345359c8c5a54f37be04e42",
        "6562c84c184927224931e80b8277ae64bf3867efcbf267a3d1934c326586babc"),
    "Radial.Laws": (
        "e088d3ca0d00f6016d0674042e11a93b27f5584b026cd13e5b4410db993b4556",
        "0cc825a29146446e1f665854d6fc33f0b209f330ddf3fe76900d5f96befaa5c0"),
    "Radial.Choice": (
        "acb44edb9f7b7a6ce5b2295f9bb83d0654070da8b9ac43c0ee5c456690264249",
        "776acaf86c58609776d6bfaca87b4ad502d50fcaf893802ed720eece923c7f54"),
    "Radial.Prices": (
        "bd1ee403573e9fe7a2bcb52ab5cb19d9a05124602300759fd3ce226722549b54",
        "8fa222d9c7498fe8165fb1490e8448e4b73b73bcfa312443e9aec8890e1a6aa6"),
    "Radial.Growth": (
        "e0b7fc77271669944299ee1561e55ca10eeedd4514e8d22e20ad600b1cea1cbc",
        "91bc43c25e8271c7c996011f2127739f18c75330e96827263c90f3b9b9b440f8"),
    "Radial.Readings": (
        "316f2c0f6887123f12268305b8ef6f946fda1b6ec45210dec987b77368bc200b",
        "d79a082c7e006c7783b2acbb31aa73b15eb119bad067387dc19fb16454314ab6"),
    "Radial.Endpoint": (
        "bfa50645bb5bf01a6ba37edfd78b6a0be13ac8ae17d3afd324f33a058e70127b",
        "d0e14fc00b539d47f9546d12fe642792de73e022c472300478a522bbbbc09fde"),
    "Thickness.Transfer": (
        "f310a93145427de214a3a21a788ce24d3a2da391fe669ce151aea8434733f596",
        "393cf14a7e1159a43755f89c68f4917bf4d068ea66148755a51e7fd895a39f47"),
    "Thickness.Overlap": (
        "ebb0b4dbf534d094338a2614802091433d76789d1f7dd3f84b338c2e6de17a51",
        "4bc21e31f8976c14382caf05be1b93776ec97bfbcccb7cf81ca6d843fe4ed574"),
    "Thickness.Budget": (
        "02dd605182dc79fef027ade58f198e59b7aed3678245130e8ded697169536d67",
        "c5a0c78c695cf8b27d67b1b28917dbaf36f03929c9a0f9e84a0308a8e64cf315"),
    "Thickness.Blocks": (
        "839ae951875180fa814743b84562c0505590580d62d0e48843f4bfec9956b385",
        "f0c435545ed2aa9147377b4a8b7c7ba3d0e1d0991fad246bd72e8f9443f8a0f7"),
    "Thickness.Haar": (
        "9a22404f2e7678abff5a3c147d745c34f31ba91a6c29ad19124979e31408b4bf",
        "8437cfcea7de336e83b537f28050e6dbe87438a24274f97f23f5ddd2c82e7bfd"),
    "Thickness.Letters": (
        "303bedb3186948b4cd96ad6889233dc343afc50b3d4e21ad26e41847d9c16a2b",
        "aaf73772114ec72892d8269bcff42fedc5c6c81a4c227b9c297f18c34c46fbf2"),
    "Thickness.Affine": (
        "0c1f2546390e274e1cba9057863a27108511d5e7fce812a57508f370a11cf9d9",
        "2cf17bc1842027603134357773c2b31601e9e57e0fced0237c70943ef9a83a23"),
    "Thickness.Point": (
        "e5f2b81a79daaba755dc3bebab2e6860548e4a323217e287400231ebcf128016",
        "88f6eb66c8686f79f0799dd4a165c2852f9481709f6f65eaa2f20aa26f5cf875"),
    "Recognition.Grid": (
        "58c5e7afebf5e1e8a664bc6f47750d978b36ae1d85ccc77f4966a04afd26f35d",
        "feba5fdd7da882ea195e990fd5cbe262de2c4d56a4d1472656c41b06cb163e14"),
    "Recognition.Beam": (
        "3ca0cff1b7a8e4d5de17fa85502b121684bca447f4958f46b71d5f0bdfd10855",
        "36a615683a4e367e833c0a8b58429e373305c030f47c3d322b91d819eb0ea0d7"),
    "Recognition.Selection": (
        "94b70b7d94669c99a3ae1b258b29499405720efc630f1423bf1bd1ab287a88e2",
        "0fc5a50a72769e54786323be2076241bb17106c22994bbeeca3d4035e2ec55e7"),
    "Recognition.Timing": (
        "1dcb041e0226fd6dcbb93dfb07c37c6fe5e2aa1967ef1d029cbc9303a4115d28",
        "593b497dab274a1a69628f5a208be4f8ef71c23d5546548509a6b99af48b6b67"),
    "Recognition.Fields": (
        "22f384b9f4a792b7c7c5e28122f89459fbd3803508fcaf1dc34784adb8380988",
        "050a82b8d7d011177c994eada4afca6d60e16d3b2ffd8bfc8fe16973caf5a632"),
    "Recognition.Words": (
        "7dde33ccc203bc8c5edcd14e4f54a38d44bb9bec11de981f0ec7fe4dae754afb",
        "187d0a9c94416ba64f83e6a3a6ffc52e864f5ed3193ecbe2d439340bd0db76d5"),
    "Recognition.Observation": (
        "630c23c4d9e1b1cbf439b165737698e852df42bfbbbdf61c971678541135bd5e",
        "717cb9a08c2f89d73b0e7ef8c1c43690d5f6d4c6a6cc27a8b59de4c3f0f943b7"),
    "Recognition.Gap": (
        "822fc16a9d90dcf95a1968d8e5a2c4c6a5842da966410475b34d7880661164c5",
        "b9d52c5244868abb4c8f6b9c11d2bb143baa0beaba21988cde750732698c3048"),
    "Recognition.Support": (
        "09ec77ac68a66ed0709669f10735e64cdb9dc209810f5ff7d952b6b94f1ef013",
        "50ab7954961afcb8abe416966a88c4a7d42716ad0d30edb05d3c6f3ff23e12d9"),
    "Recognition.Density": (
        "ead2c89661e025d72705e3b15b8306ac8ff67d119432f27b84ec7756aec705e9",
        "6c2e1ca7830130c685774209a3d48c9998545fd35c95d09db0c0519dcc8acb2b"),
    "Recognition.Volume": (
        "a0dbd78db5ea3e2f05fcda6ac34505812e65dfbf94b99b2bcd5ea9fc131b05cb",
        "686b0c33f5487da32201b88e787b9fece1c36a6f04e545cef9ac77a248a79494"),
    "Recognition.Endpoint": (
        "f5067a49d5c89d0cfbcec9e20e4917c214d3422fc09b8f7c6d379ecb7c9ca1c1",
        "ff57d70703930780bc9c1cdd1bf7c28d99a76a2736ee18818cca8dffbbb7a315"),
    "Likelihood.Averages": (
        "aa4eea7aa47541d81ca0f5023b1420e82121828e071f1dc872c5c4dc91bc41fd",
        "5433edc5ecdb56f93d49268237152cafdb10161359e67cae62afd9623771cf79"),
    "Likelihood.Letters": (
        "4bc5e70860b71b3a81bc06044368103e5f61a55d1e61a920a0ad6603deabfb95",
        "d08f733a2af0068efa7885923baeda959df97fef924a945a6759329f147d1073"),
    "Likelihood.Iteration": (
        "3ea1c78b9cb4f4df9c2553482e1dcba0eea38c67dd7b15fad6147187959e8024",
        "b730c5ae83f94ac7db038e3d48fcabff5af7aed96d88b1191ebe2dc7c0108cdb"),
    "Likelihood.Information": (
        "d8e7e816bfa0034afeecbfb141c83cdc36680f0164ffedafbab9c3f629735715",
        "dbcb1e2286366ca54765b0c6e1a91a3b413bda669da9c8e9f73679e4302bbd2b"),
    "Likelihood.Exact": (
        "08c228fe3f3dd7afe38d90d7363a2724b7883649bdf6bf6a1725abbe25bd263c",
        "7b7f43d8b4516600685b8ed673cdd3f2757a166cae3e5c5b9ade22b6aff2d7e2"),
    "Likelihood.Cuts": (
        "161475abc4f09e90ea461c99b1376f5d50b3d40eb13d0a939cd77df22d3eee41",
        "524e24f33860472f3767692881020ce7d652f4b0c77fe47df66709b2f6fbb7d3"),
    "Likelihood.Sampling": (
        "bbb93eb4cf0b4fd850a91a94093d7c1ffee391662480fa302dfa0233baf15869",
        "624d069d8b07869ea9a24ea5c137ce6031506bb7ec91675dc3944f11ea0ac482"),
    "Likelihood.Directions": (
        "bd55ae38ca5538fb6cc8c1461ccb63e293d45a0f8143a3a501e70d688e3f26d1",
        "8a300f730d491791e393520c6c38a9b97d55e45ba2138211b84451a508092ec0"),
    "Likelihood.Frame": (
        "b283830b5444126bbaba15416e129e5279d05e5c046b6559d93f36966da8c0e8",
        "c487d63c6a6a72dd70a11953ae4eb0d93bd585f6b88189df34598efa6edca346"),
    "Likelihood.Tail": (
        "360e617f40e6b643620ac9e5b9803066187ca6744661676e3aa2b2134b6fa86a",
        "b763a1a0657ceb4c3223bb36a4878d469c566ba74daf99ca747b32d9a34d02e3"),
    "Likelihood.Entropy": (
        "6d901d8865ad2de51b774937fb851ec55dc4682f8d52defdf2eed7dcf8076174",
        "09569649b61be0a7311df6f6bde071a09d360f1940e0a94052f32b48d5e55044"),
    "Likelihood.Reference": (
        "0006e24b9e3c4219233d45e17f02504a60677b14b5da373fa3e91b12cdb09c1e",
        "9675c88560f7294f53adf5b7714657d3f41cc86942a510d7fb14b900212ce758"),
    "Likelihood.Column": (
        "93ccaa055ae55ee7225e974227233c72169ed104bcd1a504dcebf27a35cb7131",
        "5c82a43c8fe31a607f46b11764e575849c1bf40e8449ea497becfb825f14d0f5"),
    "Mesh.Boxes": (
        "f8f39324a52c3c64b5cb8cb32b0a5d162c00130fe90d1b088f162e86d1a39399",
        "7886bbff5818a9f33cc5e6cd2d030aca4ae78471a8fd72a861418805c5343469"),
    "Mesh.Reports": (
        "c37a987986cb9e81f45df1d8bb37525cf1993043f68b2c1a31cbf312f8ca7819",
        "65a164f9d1a23c894265d006ea87945b15d0a420395968a68d6728a6c476e808"),
    "Mesh.Residual": (
        "fdc30b5519b5e35524ad0350288130aa23c6aee374c99321ef6a85e17c33576d",
        "36e13a16d92097b5fb6259fcb0b4ee5e71c88b62ec1e23211eda0131806042df"),
    "Mesh.Singular": (
        "db279284dbc8dda9f195537ccab179dfd3c325ede0d99870fe070d99c0ff1c6d",
        "6a031318537768bbe0e1b67f0776efceb6bf6159ead8edb7405770d7a3d8249d"),
    "Mesh.Stationary": (
        "a68a559f38d74a25a0746896c768d7dbeb03711f2a12ef69c9a393f6ede999c2",
        "7c3c090052c99a132c19c3cc922c640eca1f5260ff22e1105fe3be237dea14b2"),
    "Mesh.Cutoff": (
        "c8e98e2543661e3c82ac8e5740113308bfa525b2bd08dfabac85331a06d30765",
        "f19072ecc1186f1ee5f0fd778cc858bbb69010beb38d5072fcec63e50914073b"),
    "Mesh.Column": (
        "77f9b5d420009d8b63e0cee308541535bb7f683f6504479ea7b156a5765c8ce9",
        "d6911c50c8948bf41f26ad9b39ed5efa6b9bf80b103f01239aadb6721bf11ba9"),
    "Mesh.Transverse": (
        "fd0de206dab36d7fb2e11421022aedd7f94d3274727370bb1c9617289431c24e",
        "96bdd09e7286249bcb4339cf79c6ba9579aa28c914038aa077035362c7508cf0"),
    "Mesh.Tests": (
        "c9b24fe0965b5e41d582e54285718149c362e78582dac2b89eab59c9188a39b6",
        "a444010df6df824c0fb8dcea8ec1d5d00ec89963bbac097779db18f4d7a802e1"),
    "Mesh.Adjacent": (
        "6f8319a9b2538fdcd1414c0e1ee5c7b6b2f5b358d451ee1a238ecc0cf7829ed7",
        "15d648eabdda6f08f1412957cb9b4183dfe851b24f30736bf5fefcf8ba5abaf3"),
    "Mesh.Recovery": (
        "f5b2fabe434d0c09abadb3f28df247431a7c2e9c1282433fb5d9447790f9a834",
        "57302447736ac51d052193125ade9394c3f3d549d101e2095db9c562498adf51"),
    "Fibres.Selection": (
        "248ca5103632139d6183499b283c025be0c5b6b6844254de411feee80000bed7",
        "ca260ec908657a5098d5c1b86c808c3c22d8ad2a8da6d32c2176a604c62593b1"),
    "Fibres.KernelLaw": (
        "d673f94c7761fd1f7bcdcaae613e30922c1ac6338e7f10169ae6f24ec869689d",
        "c2895836be4199d23a9559558d72a9e1196cdbcad1c91a4b62720b4500b39488"),
    "Fibres.SmallBalls": (
        "eff53f636b385c3a323e3fccaff3b8b15be07c0dcde86be1d4ac32423de119e1",
        "9f11abbf4177817e514a67bf367c9f1fdaba55dfce8c2ca32b7ef9795d57505c"),
    "Fibres.Movement": (
        "f8881e2557192b0d271eea9800643d7dcb905536efff065ba75d436ca603737e",
        "015fa851be90f78f8a46412d95e3ea3ed93812084e3ad37d560bfc3137d21127"),
    "Fibres.Graphs": (
        "31e609353ab45a7c8b3eeea6fbfbee0d4f30f601897fd3b785e92d4335fc4335",
        "b88f619e15d87400e894e74613e010269c4fcacf58a88accb015d04067c3ae6d"),
    "Fibres.Directions": (
        "0ea3962715463b4a3b44dacafc85b987f0d4317805f5be9327c877ba821409f0",
        "e720506a9ac6d3f3a5de8cb7d1188af392eaabfc71fce9250e7e37aea6bba979"),
    "Fibres.Deletion": (
        "081f6a5c7df1cf71000fbe0107682e31795482b564ff8fbbc9226496b8e7a336",
        "a7fd6313b2e4c45877af0f82e7e5d0d7ceb52e84dc1b3e5216d09c67c9bb12c0"),
    "Fibres.Common": (
        "922a56bc191a4abf8fa3a5e7ae6810740a26a5ead0b65bc1fa13ece93d572724",
        "8baa3cf3ea40bcde6b4846cb58890d1feb7b7f3ba7ff2c3e586d062081d2a0b5"),
    "Fibres.Reference": (
        "80b7efb609c98e1de47d38cff2dab3e74b6996f0142e782b62e206750c312ae5",
        "92a471b51391f762d217303efd89c2a277085744fcd9ce26b0a3d037c49fe8ad"),
    "Signal.Predictor": (
        "b74ce2b93cb0b8d02aad438496cbc24602673f01d6379c2f64e4659b407a8ad2",
        "bd5726d85f0e5043d1d221e425182febf2aa2df547a62369920fb8a10747e36b"),
    "Signal.Separation": (
        "eeeaeacd1f09305ca744e40bb1a26a14a62ad28e14a0d9b380215c4ef60586d0",
        "a119d44f011611432c1ec443c356f6573dce1f45b63887efbacdc863ddb0faef"),
    "Signal.Information": (
        "42a236e0bf48b83f1b8b5164c0921d7b1e07c065d733dd3acaf521b1f5934d44",
        "0c000b3668c58d5a3b25686b6e4b4663174cbe4bf25fe91a56db8f3cb6456c8a"),
    "Signal.Path": (
        "77df6201cefebd1732c1707faab8f7c4c53a7f9306c55125d56b69472f894637",
        "04be609c1f91558d436a7a8ccee093b707a08ada84cba3470191b11699abe622"),
    "Signal.Mixtures": (
        "d693af7b77331e4facd2a2cff7b7548a3dd9ff5b6daa0adc5e04f651fdbb2d0e",
        "edf4f40c17d92dd3f5d4c579c92a7b31f1dc14b451428eccba0bcf25a5c9e9d9"),
    "Signal.Dimension": (
        "5c39ac23f890435432e8b46eb188889516fcf86c29a143e324a66289de7eafa5",
        "2d3e55bfd21f9836eca1f367f3fb61cf187a9796acbefb7536bbdc7c919f0845"),
    "Signal.Scalar": (
        "064825b537c79694f95af263f02a2af51eeb0de6f3319e32cf0a45fc859c06a6",
        "92d75e5d1e1370ce4640206090149f715711593203f07a3f67c35f391e709636"),
    "Signal.Conditioning": (
        "6d03d58e15fda73df7e4f03c180e0306745a99cf16b6487875885f67746bbfa7",
        "5ef8bc4df2abc097268e9bf0ef464ccaa390b1413b492455b97a2e4ab7fa2ec0"),
    "Signal.Frame": (
        "cf14f407879385245ed96c4a15827d08006964b4e231a21ef11c61001cb04431",
        "5a28123aef54bda407834bf92e93f7e7ef38fe2944fed6f3700f82eb0a416c8e"),
    "Triangles.Inversion": (
        "79771430d3db421aa364575258ea4d36b8afbbac459011a4d2749d6bd4f125ac",
        "90946420148053d864608c79ad48f2a034eca01bc7f9352cf89865c11c2c6f3d"),
    "Triangles.Heads": (
        "240d2148fcaaef5bb46a1b7f7e43a3e6509b97db237e27137d11404aa3123b85",
        "8669d16f8c952cf0a39a72e3e8fb77b451812314f25795b90e7d48d8526602dc"),
    "Triangles.Estimates": (
        "2345af3448d2f890fd8973e196fba0988eb8f891ebbedc55a999c4c81d88f493",
        "4072fffe559b01cd356dafe6b8e824e551d3dd1543c882120ba67bf9e4aee8e6"),
    "Triangles.Row": (
        "3d0f8e54db558ca20584c70d70b05ec121c23771d080cc010173412cf582746d",
        "283152794aa73aafc0dcbbfcb04855248435ce8aa768b5f3d01304ae4db1a136"),
    "Triangles.Plan": (
        "719b495c99756fe3cec8e97a47bf9679430beca2e4c1ae9cc66d42a4609f8aaf",
        "49dc3bd4d0e6f25397884cac86ea2f9263c8f2f87ab7650f51a90482ca87938c"),
    "Triangles.Product": (
        "43376cfe52e52c849b77994a4942c76c269ff391b7be5fd2755a95fc90d2331e",
        "f7096c9690d1ce506804efe0fa40ae04c786ddcc6092c443362cd5f3a010a251"),
    "Triangles.Along": (
        "e653edbfd8e4a8fdb78c522840b33c9716a9e842fe73eb28f91b99ea2bd64756",
        "79fcaf28befc2e016b6c7940d77ad318d03a8be01cbc0edb8e9785e05176de27"),
    "Triangles.Selection": (
        "2be2e4202e620d896df0e61ccb904a90f18d688576173992911379cd7e18b168",
        "d25ef73b0273e725c5d10f81ee17886d752ea8803a54e4f6a08f4ca827cfc153"),
    "Triangles.Key": (
        "2428d892fb00ce2ff95038297aa4c42322ceae38eba93d903254a88c2ac79e8d",
        "44a49130ea80f7a220b2807f4bc4aa8b36f93539d8ea3f468bab39f38cc078f1"),
    "Triangles.Recovery": (
        "ef85030bc74d1bdb1124062aa45352cdb0a602eff27fa8ce24ea3114637f1516",
        "e8966b4eb7b18266cda0a26ab4efdb57e03a0e5fd1b0e5ae92d5213f5af7ddb0"),
    "Past.Shift": (
        "4ac1ecfa902178910ae267a5d1bf256b2bd72700e82459738b511f076d143eea",
        "52123b734d365e1d5406e1554b4ae86c08565b95adfe440336f6570b9a12032e"),
    "Past.PastLaw": (
        "18d3be002f8d3ca61f2187724b94d23c01ae765b9dcab8d3ff43e76f29aa1990",
        "5f375673dd8b8c0719e6952e1bce0c0a0e8c63ebf3c15cf95e8e29564e399e6d"),
    "Past.Reference": (
        "397e84c560ee16d21d6aff28295c0ffe88070038ce3063aefcf59d35cecd816b",
        "26aeac6decd0b3feb52eb6db65c404fc925ecfc61725906aed097966497de181"),
    "Past.Algebraic": (
        "fe43e75b9fa498e0a08f7c511901b78ef1cc0116989778c6e89036f9f326acf0",
        "8884902b4aeee2c2135bae0ac10deda63f8f878d3971ebd569855784165ecf0e"),
    "Past.Coordinates": (
        "2c6ec0db26e9e735dd4591c44097c6769858686cacb5eb2afdcbb2d720fd95bc",
        "bb604a6a18f45b3302ae4cb5d8d4525407caad1eefdfb9b8570206251c6acfa4"),
    "Past.Frame": (
        "bcf50fd7481a2fbc8d82dd416187f393854fc833357449ce149fb5e647d3be9b",
        "e02fbe99d4d8d6b641106c0f2c9e46db76ee350e8cbb1878d328a8c92c99fa11"),
    "Past.Location": (
        "9e1cb230559d6099ec9d5abe85059649d399c515b1c12aebabdfa74224aa66ab",
        "5ba69c31e9b09e82c37e08426fa7a57f39611d414f2b548b12ed927ac7acff17"),
    "Past.Cut": (
        "edaffed6efb7347c29d1ed5d29ee6c97335212ed3677d7c21168700e7270ddeb",
        "42bac6e143df149061f2aeb174944b5a0735c76290eef614d171d6575b754e94"),
    "Past.Deficit": (
        "36cb12efdce6fb93a20c88c9ede49fbac51d3fba004e12ffa1e1ac1636ecf763",
        "f9ce81ed93986fa6d75e2c08028e9a06853aab67566073cb5bbc6bc3a662c9d2"),
    "Shorten.Sections": (
        "7c78ccd303d9ce1bf8fd334f40f2fffa435ec4eca28ec7a3f8c25dca7f82697a",
        "a4560ad454edb8b0d2baae5a9b7a40ff28f6b1728f6a79d28a3fb0c2f607f519"),
    "Shorten.Choice": (
        "8f117db974a6f55c0347d5e0013e3ac7e15413f14165b2c4230429642a585b1b",
        "58f2df6207cdd9e1b35710ef62474e097194dba74d1f77c1ca756b99f48f0559"),
    "Shorten.Terminal": (
        "3b254c701ef760b70a08b901f9119ba15b852b4ff65e04a7d10e96d5f8f938e0",
        "4d9efc8c2c4678bbcc91e6f44b93f195fcd48408bd5df19bea9bcda072d958e0"),
    "Shorten.Earlier": (
        "fefd62ef1bd4d26dcc0dcf7b35a50a2d5ef8363372c1d08f2e32de5e8aa7cc20",
        "07e8dd6e6ae65468b5a38a0b617bc1eac714dce03ea9ded81d7bfe200af68cf9"),
    "Shorten.Columns": (
        "f0b7c1c524d7679625fd9879ca9c737495e40438361b3ae29ceb63def4a7c820",
        "5c5fa4c2471e0953a3270801bc32c143ff46ac9e4a31185842ab4fcf326b72d4"),
    "Shorten.Prices": (
        "557670b9b7f43ad984f20a40686dce8f08889639bfe6637fa9aabc5d6af7c826",
        "31467faab3ab3cbad94ed1735e0ef5ff082582b92751621d784a007abb5f2ecc"),
    "Shorten.Recovery": (
        "b591a77910e6da8cb655d37b1a533e01661ccd788a548bff7a5e8e20cf8eec3c",
        "6867de0d8e332da900000bde798da888d819c963769a36e6b369e08d2d3f01f9"),
    "Shorten.Graph": (
        "2c041e1fedc77bbb69bcca4e11d8bbda21e60bffbce65503042a1ecc9d7572b8",
        "3ca5e2a8212ec76c19fd75131ac7ad6f985d7810a2698767e67a6ace3207f2fb"),
    "Shorten.Exterior": (
        "00b013291d0671974d31209a70d34ee9e0d02849464c7d3ba832e303f8b53091",
        "b1129436332c5495fd577002b65ef532a0732fe851868b5eb8873101a7093b4d"),
    "Shorten.Planes": (
        "9025aac197e3dd3c69b3fb6e81b9317bacfa49b1052147ee5e584903e6b2eab0",
        "a2dc270be75b07afcc39bccad5fe6788ec73e87643c33a2cd60a88ac559b152f"),
    "Shorten.Transfer": (
        "043b9b58a6e602e91b3fe7703cc8f04572c94e9922df1fa8ced3d88e46a37cb9",
        "1e2951dbdebeb1ad9eb1aa920a161cb0f04735b47869606c5823359961c7fd51"),
    "Wagers.Approximation": (
        "d04deed942d232fedaa31634892f646ffc148129fbffd6b3a316c30a10fe5a36",
        "234b8936609967fe2fdec3f013fc4ea88e5afd61a385ae7bb58c50e6db834346"),
    "Wagers.Scores": (
        "fa786a89f63819656b46abbf655cefdd65281dd299560e59ab6e2c34e8f2bd75",
        "c0bb3fff79ea7db8ce6ea5f2dcfa0c6f98fb97dcd5cea69c715e8fd72e6db267"),
    "Wagers.Infinite": (
        "7ce3039683c5a9fda7744200051c08220331856d3c885fa8950b26a3201b24d1",
        "d50f944fe2fc834fbe75847f2a8d612191aabc739611047939c995bb6c0bc487"),
    "Wagers.Entropy": (
        "79a2990f957d69464aa7ddd8cd314e418f1cbeb5a82f6745a6ebfb30380dbc77",
        "2285be30dcf51eb7d50db7168d9b22e073d0ec8b1b656e9ddb5646e80a9ebcde"),
    "Wagers.Fair": (
        "7c42a1d2eaeba705cddcbd46a9682cf7bed52be11daf814a531dc96795f803ac",
        "213f79a4667ba6a5ebd6294dc39b7dc13ea757b9550e6b6b75f2b1dadacab8b7"),
    "Wagers.Channel": (
        "e32bf8edb0d21bdc46c750cb96e1771ba443b9f05f7e7cebdfdac772e435e189",
        "0cd031e25815ea7fd88ec382ed6f45f933caa208faf923362bfcf01ab9ed68ab"),
    "Wagers.Budget": (
        "013d4d4626a3456419884d74f0a172b89c02a8c1412953df93d45cf39fcb4d0c",
        "9c7e12842fb123cfc4e74860d08879ce98252f824d47f5a65325fdd0f0ef083a"),
    "Wagers.Balls": (
        "d3fefd42d38408260f2fea4a2af0aa3a855d6fa29d3d778dc56f915141cd3b8f",
        "88ee860e033fb422b9a78fbcc4c2ad4cac4d0ebc66683147e020c212790da6b5"),
    "Wagers.Intervals": (
        "1ce128985b0fb10bbba912b1f62b43ce880bf4c4f1ef543cbb87b9c727587f4f",
        "636ca6682bff521c68a61c1fb995e39130bb463522398829c7656724ff1a8928"),
    "Wagers.Segment": (
        "7d7819dbcf9a4016ab187a3bdbd39f5a48569fb4ddc4e793ca5fbdda8990f2c8",
        "bb403287b00103f451a3889391ac6faddf7793374fd3a372fdf1dd21bc3138bc"),
    "Wagers.Joint": (
        "fb988036c32f88ad019e97de1c49aa42af78f0a31ca66e8af85f8ce756f01d7c",
        "d6818483dd6460c28ed0e81d0e1ee46024f2b8e88ad7244f87d089784b540152"),
    "Wagers.Rates": (
        "0188b1bc9f53e74ad36b7f5bc86183632fc3ae4fc1ae98be56e457a0dbe56b8d",
        "5b0dddf3f69fa3dc96fdae5588ba34fd25a4271e1a12c7e37e1792409a6c034c"),
    "Wagers.Capacity": (
        "33a33e1ade282d62d87473412743f786b0e1da8907d1c4592a8843613e2de169",
        "acb22a3a0ed17c67ea880ce4816ba70fc5859d9646ca4f5d04af3f583741d407"),
    "Nested.Cesaro": (
        "576a1ae701d73b2a56676f69a40799a07afd1a5dd58645aac2da88b17233e93e",
        "0e921f94d176ec8837419a77f13b55df37b15f9be87fde7a2598dda735c6c003"),
    "Nested.Inverse": (
        "2b583d2816eb141526cb9b0faad8f9a22eb6fa8851be99339816a4aa68b64881",
        "ab78d98535d1d3cf4baac0842d81eb7e0d28f33b3ac9beba717d8310e63d0bad"),
    "Nested.Orbit": (
        "151104300be09fdaf95de885d544e33cd9b5cbf83dccb1b5a882cb564d352db0",
        "14e700cc0484bb9003f0214c111d1c4404bc8a3337ba9f5641a5468d26ef79b5"),
    "Nested.Reserve": (
        "6aeb18f333c403bd3c0a471c232a1dd33cf5f3cf5aec4c6cc2c200f9c967a753",
        "8e2530f3067829811d38d89f01dcb4617eaefd72d27aeacfbf477e9847daa0e4"),
    "Nested.Tracking": (
        "55edd78e67b4c915b4fdb827148907828fa2fdd2f45d2e84b68f18294b22c6e4",
        "06067c05dfcd607b6fe3aae57e32ae24f7797a9c144559bd02339fe063705999"),
    "Nested.Times": (
        "0b4a9315b8fd8043f18b040412384ca20f8477f7f76bf582ecdd684e3619d19e",
        "a3c9be6a8a9b111d5bd3aa138aecb4a7b1eef9cbcdbd1c53e0835433fda8bfd7"),
    "Nested.Heads": (
        "b16bd621a68c266f1e54fd14defe5c325546dcec642eacc04eae34cf7adf49ba",
        "327248da657ef1c8ba14ef6c86be57e6600f417437174460b9f9580c53210c31"),
    "Nested.Dimension": (
        "9987cc775b35267c437d1aea9e75a087506be56bbaef18cbe9ae7edb8c413764",
        "70ceaf36880ffc00c844bf9c89e9edd2c5cf175bb36423ecf32bfc3bc0e87c00"),
    "Nested.Reference": (
        "5e57c2c7ff2f7cc36f94b4b2a58664f63ce3c8c4a37e1f29434d1ab58b70aaf3",
        "2d7727972dfc2da4247cb6b454696063e1d7b69f6664dab96204c26bd2a63f16"),
    "Nested.Decoder": (
        "fbfd13e1bdf3524fdce168c8f4a7bd15c30800aac02eba166a3c92d5b262d8bb",
        "8dd94a8ef84e5ae2fb77486626743f4cbd55ebedf16b42cc37564292aea7e803"),
    "Jets.Finite": (
        "ecf541c9e6d1aea8af7b7978192a77ca41e325fbb25a438e65dd40e99e0a2bc1",
        "ef924a34521ad7525d273e55438ba538ed6a08f4d7224a7c5806fa8570a08534"),
    "Jets.Taylor": (
        "4a7084c4b2b9c4f28afb011b62bb3f77d4d00ed92f77ceea59640a5603e6e69c",
        "c7647e20ca7f935f6293c254f4580967deb4162638fdf207c4358abadba7dd33"),
    "Jets.Obstruction": (
        "1c21306f650e6ce793652d8560bfd40a77a7987cb8fb197e3f6eacdcf98102d6",
        "88427bac8b07a3d596baa8652ace1586dc61c43a1e14e62de2da78f598e64c74"),
    "Jets.Sampling": (
        "9d89684b5ae6544316c1fd90afc9522abe6e3fe4588ea774e1cb97ec5626489e",
        "f76e1b7a37a05d164eb3345f6024cef95a7f225dde0e6878cd11a6fb9be0ad41"),
    "Jets.Lifts": (
        "9e32a95a6db77ee373a332e57b75fecb4df91af8029a575919e67fce3d36bcd5",
        "c10a68a39c6b040e06f2e19f87a4b4f178198c5c4e31fa06f8fddc89c2ab612c"),
    "Jets.Products": (
        "1f4591784386765d6e1f93c559c326b6f24a4e6e7558b1aac911f79eae163287",
        "c2250e973815a5f16ebfd2be73daf8af0beeef752f05c310d3342d5086c4e1ad"),
    "Jets.Affine": (
        "9e768332ca201a555a540eee3f704b0deeb3d379d0dc14d0454d26d5c326abdb",
        "1ef58f4cdc65b139cded09415d880b0de5530c5c74dd40eaff2393d71000c046"),
    "WalkPotentials": (
        "6e72b324398906893f2beea47d34768b870628de4db75ea3a6187ee5eece1a8b",
        "5f82d49f02356537abd3b5f450c53f4026904d6176c5f25c66ef0b6337ca6192"),
    "OrderedPrices": (
        "534f267d023277e0347faefac896a817db3c4b67e936fc5fe8ec7f15b89e4116",
        "3e98d2e5a012bee85f20dc9775868a4f251cb33591bb6e57a6cbc40883ed58ca"),
    "PivotQueries": (
        "4f4dd5236bfcc456ea37c157816978ee194354e62881476ce71d4d5ef81afe76",
        "356fbd57de103db6ee3259e3846ed60f4b92e2439234b1af31ca49e52131cff8"),
    "PriceGeometry": (
        "7e54998e31bbe79dc8e55be98a61e489e4b81a6fac7f6b08df442ffb3e35aba0",
        "b28078a5b4ba136b0027b06b9e02ad8efba3fbe1a076a6fcaec0d50875ec4cae"),
    "SharpBounds": (
        "5fb575fa87110334dfc3c95087eda26ada863ded3b4343be4a6578c11fa5c2c3",
        "03584ee106f405b4a72e4b37e5618b9cbe07405ce148efb6218b757ff58798ae"),
    "LinearCompression": (
        "b967c6852b02bc46ad7bad06023e3a2789dc3129ad67ad45cab4ba0b7076df10",
        "400c620ee574eec6dc02f00909d18abedf330cc6f7b081aced0b45521e34b344"),
    "AnalyticDirections": (
        "3a772f3de827f392cc889469b3cc3c7183bd21365ad64cc2835d73ab0b1cc091",
        "ca4d91167d3b250da0286d48ff32835f05826fbd5f6d15c53d7ca91174e1c977"),
    "GenericColumns": (
        "08f424e0f5240c9b4b0fd316a6923c0252f2f3b776678b5bf0cb41551cf4fcee",
        "8607a391e57d9648d303004b8f792deaad21a6173a9333a980b5c09ef85a85df"),
    "SharpProbes": (
        "f1def00cda945e92f3fe5d68ef5ae703fbb33892391e216c9cc8d324e35ced6e",
        "5048cc132404331fe4cb84e7a08c97622419ea816524fd2d3121fd34ccde66d1"),
    "Ranks.Minors": (
        "39bf37c2ba447e93202abb6991e6e020dbb640dc7b27ba74219a74d30d6cdc4e",
        "ef13b782d3ee321f5a7376bc12b439aa8910022967a65ca31fa0d54d0b855d6a"),
    "Ranks.Chart": (
        "e4709706222e0ae020138ad6b86f45fd56aaf3d2e0b496811cd76e319ebc31d5",
        "ab2e41d0a8ea3232a847a35f38a6f125645f6663e4b46454a2d21709f5adaddf"),
    "Ranks.Local": (
        "e34aed7b799c89ff3ee6d22d2d99ae7b2766b83319372d0e18bf7ec5e6b445bd",
        "b1b84ec62ae5ec520c3c3e1d82ff3846b5950933985c42bfe97f48de8a29b746"),
    "Ranks.Prices": (
        "52e233a78a7ed0085936c229926a8bfb277add8eada90fa1e9bfde939f9e77f9",
        "fa2deb68653f6963851a6771c01bc86dd0f7a5812adac975d3987617e96a6acd"),
    "Ranks.Changes": (
        "1f7fe54d956e1d812ee2d9c266d72897069e4d0c3e4c90220b3d3e8aad04c376",
        "32d35d8a64797fa345e9285e1e761c24fe4fb32de6dd500176f282b5f2c25409"),
    "Ranks.Elimination": (
        "229e37ee13fab55644d695caa89fcada629576d86d8bb54c6b99a4e8e24de05b",
        "9bbe6cf3701312339f74a0a20fbbd2a855d3ccf1dc0bf821d1ab04429db935f5"),
    "Ranks.Derivative": (
        "a0965cb38be7b9e0111baeebd8e91006f9b311bcf20a85693db3fb3bfa71546c",
        "0de2d52b4817d9036920f61fd7c95c6c47435fe07cc583e0ec8fdb7ef54f740d"),
    "Ranks.Marks": (
        "ff200e672c401b6cacf54865e785e59160fd229792d7c9a681b90a0f0d38831e",
        "7b2a4675be90ccdbf77d33440fe19630453ca781281f3c8f52c755ca65caf822"),
    "Readings.Sampling": (
        "8c489dba1d492ddb6de1a0d5d7e89c03ce6b53aabe7ee9b00ca713c7c50838e5",
        "705f8df1607e3e2d2d4b1c68c2e0e2bbc88126a1f79e5e7877b62fd9c30446d7"),
    "Readings.Grid": (
        "3d08c631aa667b135ece5ccfcb79f0e6f3a805938fc059ccdc8b6a3d3f8a9fba",
        "561dcdf587f760b7eab63f85f3dda95dce0665e99b33c70417b96d3b971178b8"),
    "Readings.Clocks": (
        "64faebc918f44a80bac4461e4c010116085e49f805f44abe37d065a2de5e7b69",
        "98530941a014dfb4470de0e59f92f400eef1e1ad2edce0308fcac02dffdb0efd"),
    "Readings.Scaling": (
        "0f4bd534d35951f2a22eb36d4eefdd9ffece644c94d9aeeccec33fd8cef805a1",
        "536f5f7b618d7df911757d003480ef904cb532250329a6d8dbcc9cb1ff0a97a7"),
    "Readings.Restrictions": (
        "4aeb659293c81bcfb2e1c3140d6b7368e2daedfaa6a80a27149028537883ad06",
        "3ebd9037eee4f743b4d7a8fd769f8436fad6f6c7265daf2f2623bc73050dc642"),
    "Readings.Conditioning": (
        "d4d93c93ae7212d9726e0a17971bb07b7e2823c399e1d6837098a8e806e5db08",
        "3fd77273e88597f37803caa09c0a72eb7b669ce858854718f13f8dd89e3680f9"),
    "Readings.Paths": (
        "b21aa3b834de80f3a14495a89370ff9862893ed4a462ee1ca6070d73db6700a7",
        "430e7696d1e1a3ca5f199a3a21873af43d0884ec911f8e27beb22e31e550e0fb"),
    "Readings.Inverse": (
        "617f7948361c3e5eb2d527df4cadd3f69d2df2f921b2eee13bb6a67f0c66fe4f",
        "022d8b9c30935aa6dae207360fc6d93f3f6bbc5d5f3ac1d1f6cd25f74c97da11"),
    "Readings.Prices": (
        "dc9220c0ff290b8a838914c1237ac506b26c241e1f224ee72e7be7009f2f86f4",
        "caa47fa60674edd8e5543fe556a7615775b88e1edd8a7e50dcc9a78706f446bf"),
    "Readings.Error": (
        "086de88b0249c4eb5ee2046021bc1135d850c97af9b15837b4c4b13dab89579d",
        "3f4369a54728010df0808a5bfed1b945d23d6d8a1c6f341c2f542c4734cd315a"),
    "Readings.Menu": (
        "30f41f745d69db1b2015c3bfa41b95fea117db725ef70f343326fd237c6db556",
        "4e4ff2fa1a30810235a2651c6f02bff9849aa1e91230f66e73db986f91c2e93d"),
    "LocalUpper.Lists": (
        "26862e5fb9fe9eff0c16820114580120fb399f43d9b918c8398c17dcc20b280e",
        "5902530b115f28a659bb9f46b5e0c51ffa0b78c28791723e77f5377e9c330658"),
    "LocalUpper.Grid": (
        "e6c1ed1934774977fd95dcbce24f1fede4db9455b9cff2f131a5b6e047d3110c",
        "75787911a471fec98d1db94dbb215acb4291a2e27d0f4d9f0deaf3fec4d98b2a"),
    "LocalUpper.Return": (
        "4754b47e01199b0a24b97d27f579ba9ad041f1bd7cc461bc2424acc8f445f624",
        "867e5a240acb9bd0569c8d9e1c71a827c6a8eb886d36a596ce3d0862dd82ffc7"),
    "LocalUpper.Cover": (
        "3a3a1daec13c312fe6f35594686b277377f45c6a8979a19ebf7124844f1cf04c",
        "b75555cd1398dca2650f3787f81148a8fd959cd22dfc354b3f7f9f5a1dca8fec"),
    "LocalUpper.Radii": (
        "2552999dd625f5c62e645773095dd8f04985e2cb2fd8900b0b5b537d202f60ac",
        "ade633a8e3ff883f719ff31e254ba0bc300a76a1252faed93905514a1f9f8cdb"),
    "LocalUpper.Column": (
        "a54a7bbdd43231cbddc011592395a44eb89e35d470c2b41e5d30e486ef77c284",
        "6ac19b340c5109f915afde23d81f199c78c6ea84c0e5f5c5976b2f55d61ce981"),
    "LocalUpper.Ambient": (
        "b73da34c4ac0dc26986a06b5f757f01304d0b2a99edb66cef11c34777e173fa4",
        "48027b68174c0fc1a16377591f3f699dfab0da72e61711c52d0d4f36b064a758"),
    "LocalUpper.Ceiling": (
        "0f4e44a720eeae31f231840e580d33e611f6910153be7e0c9bf767eef7d754ad",
        "aa196b76c6f5fe1191bbc9342d23e54b59ecac9afea4a2b41fb78d800de29252"),
    "LocalUpper.Full": (
        "dfbddb045c39d573a9723eaf48bbd8d5c239793253fe94ea1c832bc8999059de",
        "145ee1154112b1b0bbfa2a917b5dc6c62182f1afcdf50ff4e18bbb415e93bb1d"),
    "LocalUpper.Exact": (
        "b7e516b823f74fa2a8161571300a35979feeb2d957b21d11a3365177832e1e22",
        "7ee80a058ea2ef97ba2170e7e7f94b50e8e95aeae5a2b2009ad9acb71de17a17"),
    "LocalUpper.Chart": (
        "8b2b1c3579fb2a35d56cc5e6467c06d2124ad3c05417f8c8e07573dc96a2f2c6",
        "dbff21e8cb5e3acea6fb3b7cac6a88755938016c266c3709f840dda2348edfac"),
    "LocalUpper.Application": (
        "e4aa21fdac117e166134cfb37daa6a827f0d9ca43d4707b9d224f481830d82e4",
        "1bf26aa305e6fcc97842e9188eef01ba7c1f24347e4c85b4d9f8afcc7108ad8e"),
    "Increments.Growth": (
        "3d2d33c5ba64f0eec1aca3a5aebeddcde3bd4797a1b95c24e5f34a4d4fe6fe95",
        "b7a4a093c3e77cf043a5138cb92f90572c7bdbfa08da3f85f10f0ff32b2cb271"),
    "Increments.Scalar": (
        "c97a7db51a496a8de1cce91de7d8a19396f453a127823157d549a0550cca6d49",
        "d78d3c20311a0953b3920e93af445f581256d345eade262b82a767bedab4a64e"),
    "Increments.Information": (
        "64dd1a88ceb9f0071a766ad724a1c1d220eca087ce0206ec0adb21c6a3373a06",
        "70fc77754150c9bfbc9640b163c4c13522436efbc4b68c5a2cdfba21933accbe"),
    "Increments.Value": (
        "79eb0aca715d1569a4b2264492170b0c8221d56e0c5113d18971e15bf968c8c7",
        "abc95144a9bd42c60ec1ddd8b37ba4a4c4ed5a061a7731efbd95e834d2bb40f5"),
    "Increments.Loss": (
        "a6473f3a3a276a0c2ba1fb951d59e69c330e98e5114d5ad29374e9a85ba03136",
        "1581ab9f34de7804edb05cb484bf94a2f95345a513bcb7a795f1876062bed0cf"),
    "Increments.Bounds": (
        "a8018e7c7c91478de3c7a68cf02effaf7aac82184519f1b0c7e8ea01692334b1",
        "41e5ddfbc9be12631d92fb8c0753b8b578bf0824f5602388bb6aa798be1cb4c6"),
    "Increments.Data": (
        "833bc85c95e32950ef25bb235e29408305c195ef1963e1e9594ea878defa9d3d",
        "c9354882768c50550399674930adf8f0e9191b549a02cbba6565fe6da40f7c03"),
    "Increments.Determinant": (
        "e3d570f0be185ad485b799a207d53d8102acffccb8cf8614c1dd0345fd138b29",
        "69a6e1223ed4c437585a4558ea5886d27ddf7e1a82c1c26bbd06c8caa1b6cdb3"),
    "Increments.Errors": (
        "9e005cb905edb7873ddff8ae9b4470edd25930afaeac46402573b1cd30475eb3",
        "a4c9f4e0a88df590aa89cb32fd30ada4a12400113922accbdff4f30113ac044a"),
    "Increments.Tests": (
        "6cfc27f80909726f72d994792a399c3938339df867de1dda2792afbabfb0ce8d",
        "030915d4d8ad6d92c12b5779bfb16bce2f4c713ddce7669c4d4a383d39cfbd47"),
    "Increments.Decoder": (
        "1059d07d2a100201ecf6e23d32b6ebed7a642c7291d0e0926f2aa6a684ad6670",
        "5dc5725e1c394b5bcfccafcc6d0a9bfeaf9419c2a4e2efc22444dcd013de06ab"),
    "Angular.Weights": (
        "fa5d5dae27153952b1e529d65b83093d8392e1d7b442986718705b6a36762c80",
        "f17f909139a21b5987433a283ae07ba2b06caba6bdfa7c66db7c400414a86c5b"),
    "Angular.Conditioning": (
        "75c30cb86d0b6bc2bb7b69afc801946ad2a8f25d0b9888fa325695a920b88ade",
        "36b30bdc4c5d8ce904041bb2140da6eaee256319478ea33f4313eb6a47469692"),
    "Angular.Transfer": (
        "a0f355877c8218afee90e1cf6249479fd8fa45ba891da635351944af620c55d2",
        "fa5130afda900fb5ea0e12353dd816c4ec2fc8f8445e78cda28188b7669856dc"),
    "Angular.Observations": (
        "643db0ba5f06f3ae0ddc0a4dea4ca8cc6de3539ed8a3da2778f1446a474e3553",
        "1b302504b663dfcb81a98cde2ed0326490cb396e431159878be829960bddfedc"),
    "Angular.Choices": (
        "8b3f7ad598ba2adbcae8f7b47d9f4db5af16c630891135d34ffbce64fdc0d6a8",
        "9c6facb3ac7af363b3cb51e462050923aa6392292601a72cfe92bed6e4a2ba04"),
    "Angular.Grid": (
        "cf06ff86576887ac8703e7adee15dbaf3ac136d93f07fe6c08328f2a24a7c189",
        "bf4f4cedf71417a826a9de43b0bd910fdd1300929e58744b276dcfb63ca26b18"),
    "Angular.Sampling": (
        "0c40375e479c2183e87155087b2349cefc0739b7c0ff188ce24035acb35b0805",
        "c43d0e027ef67d6245c6210c653878431dd6349c858172d5bca030ddaa761c24"),
    "Angular.Lengths": (
        "6f8177d76a50358a73fa3818c03001c26a3a3569c9568df77bff310c5d59d476",
        "44cc58b361b6e014759f631fb8ecd5cc46f6a6b13eb5a3cc3f91b4d5a2bcf87f"),
    "Angular.Passage": (
        "96d7b350d2abd4f44c43f7c1e975bec5596d305350f529556076330a22865366",
        "c025f85e4fdf0cd8f4c9c23e9e7641ed68f192c1c5dc1187a07787f5a4bdc772"),
    "Angular.EndpointScores": (
        "9513004ac305f28ada5682d625007b0ff8691405217c89380b5dd3fc63789ccc",
        "dfbc0aaf02298e6c75d232dec46a32fa3b68b0c3eace16abf73b915fbdd18b67"),
    "Angular.Averages": (
        "f89d5e91302ab5973c58958afb793a1d150853f7615b4bb5aa86334c4057556d",
        "100b8c09b8216cb68119cca625eb4bb724e2c527255c869bc4f714dc1049d778"),
    "Angular.Stationary": (
        "424e8296e04301a806b89ecec4531d35bcd48a8d1b15464ba979b6aadaaf3991",
        "a7590572022ea358277d50eea774506aa13ecf7d0f3c8751857df4f1bf7e7ff1"),
    "Forecasts.Predictions": (
        "bc525d284a525152fe337aabd58b79b9acc7e3b179d1b61d585dc195c9dd23cd",
        "43ad1b82eeea56815f748a2190bb3f5161643620f27e43b12057589b17b092f2"),
    "Forecasts.Histories": (
        "62d7673471f849171826f9449564234c3a74a3ab48cda0c8517be4794fe23907",
        "edcccd20706a29e8ad1164d3331cf6e3ec4b03325bbd3bb7527189cee7456396"),
    "Forecasts.Capital": (
        "257f7dbc146f07d52d02b5ee384bd819649473dcff40994bc182c6948347540c",
        "de473455357a02a1346c5b251e5781d3861c720f2d6747c83cbbe26659937f5f"),
    "Forecasts.Density": (
        "49fa6e4ddf8e89bdd4115cb713f5b179f69f9e23c614709bc6602435ab64a629",
        "45775218685fbdf2b3d537fd118ff954bb49ba1ec84a170844632714506a6938"),
    "Forecasts.Transfer": (
        "2aca4c867855e39e945a2fb7061f5291fdc1214468daab1e0540696fb5ae8178",
        "7381208b8c0a3d4b0fe2d41b11ab3dfa4e0a2f011fdd5b4b271fcde611c8b93b"),
    "Forecasts.Intervals": (
        "1e3fe164f59ad08b9fb4bd0acac90104c7178947b677738a288bae2e3e8743e2",
        "c971164f5331e72a8cecf1cf5c04130250424e7bbc511379d8a0749ad46b8a05"),
    "Forecasts.Reports": (
        "f4b709b9d447e84078ad5fe734c68f359a256d81d67007d0e40236cf1f3836e4",
        "73f5b0f6f064a1aced58410bdcf1ae5c6dd58127ac7e1c2c9ecb4bdeda42ed8a"),
    "Forecasts.Experiments": (
        "1185a7aea93d5bea0744ee6620dcdfb0bd0ac906c726765d779768a3abdf7294",
        "c3319dc83bd8c12bd9007293f5d842fa637438bc5afe2d55598b48572586291c"),
    "Forecasts.Choices": (
        "22b7c099237163a6e513c9e20dc825fe517e6106fe36653d2737934ea31ed831",
        "56287c219b006e00b89bfadf420db2d2e92082a4d0f8e7173c8dba2ae9b18185"),
    "Forecasts.Windows": (
        "d61d3d8006c0dfb29a25a2c194458cdaeb9fabae58d03db2d5c011283d57e29e",
        "94a6e9e4056afe14c46446c51316e3d9265a8fde9083a8211682b012fcc320ce"),
    "Forecasts.Grid": (
        "433aa911526ada7bd6a43cdb736cf191fdfd7cad8491755c101d7c660c0dee76",
        "1a99c627f8c146a66574e0ab1961b337d7b07d4379d15e0990a1a439cf3a397d"),
    "Forecasts.Limit": (
        "60b37fd4ee6faad1a757059435361ec026f93df52aa41c2a78f5930b1f6fad7d",
        "89fc27c9f09ab11877937cc5439d1674a79a848dd8322031cfa4f70215d098d4"),
    "Forecasts.Marks": (
        "d9d43a0a07d10b5bb21e9f8dfb6688be65395148c2c9235102cd98cd0ae73bd3",
        "bfa17b3f3883091009a667a2e2c3bb20f55dcbcd155dab374e8f62ebdd077616"),
    "MeshCounts.Lists": (
        "8451e99a98f42f1d885e98a3032409f85226738de78f8925c62abbeafe33f23d",
        "e28ae062aaae00a3fa8507fba6bdf6a42415e44e505bff1d7af198ef6990980d"),
    "MeshCounts.Fibres": (
        "78a1e82e7074ae9278da995e41b0321384be0d31166fb28f24a3f267a030757d",
        "639abcd2886894f68ce7a51e3256bf024e085148069845f9a276dffa08f739fe"),
    "MeshCounts.Retained": (
        "d738c39946e95b00112d3ff881f2ec9fd78528e39eceab97ce8b2bb235ad88d4",
        "ed59c054c5925f45cbf0cd5f2316c1c3da63c789cf82472c058e13e180afe5cd"),
    "MeshCounts.Comparison": (
        "6fef2103ac1a096bc7e2d55a83b19147a6f92863354ad2814803c4b366d85f45",
        "f5ba313b5554fa28a3f89da61ffb2040958764f71b146f1ecbd5f65d553ae097"),
    "MeshCounts.Transport": (
        "7bcdf62a412a663ae74f2dd77b38f0c98177abc65b01bb4d0e2590555b11a3c7",
        "6dd5827a3ba75e900951ce676b5f64c4a05301ce0d0a6c09309c8cb7e938948c"),
    "MeshCounts.Inventory": (
        "2907d1e4c8441ce4fa44e8fdb9dc5cfd9892a9f81233286396150023d4777f35",
        "475584613d2f07cf9b62275e5b31529a345155776c6d0bf4a54b33be39bcc931"),
    "MeshCounts.Grid": (
        "bb09c4f6f23127873d1a403b10791623ad5d1bb4ec4d7ca57f43bddfdd97d09b",
        "59fd6d0801726e0ee7ab623aa811a1edda5c8f32993c365ceb9bdcd89c4cb542"),
    "MeshCounts.Transfer": (
        "26a181902e36d3d24b01bc47315fc550ffb5b375b7b2687e33ffde078fbb21e2",
        "a59fe3d17c4740a55d56a96c354a5323b9ac28cb10839d822d49973890f26f09"),
    "MeshCounts.Marked": (
        "75d76d9e943e86636713a76b13cf3c3db1830c32ee1043c01233c143d94b89eb",
        "bd84dc3183562611f6b581e6ebe7a6fbaacfd9d9d3ac80e7d33ac6960b32cfba"),
    "FlagTiles.Shears": (
        "b4bad37610c76ea61ea630061f9b8d40b4b629b4920a5654c3046a99bb5a988d",
        "324e91ff5c058bc8b702f2723335e32b8ac7b3d8566f8488c3595119e601cce1"),
    "FlagTiles.Rounding": (
        "8973f805dddbb257c1535cec5b21a4a24db1b7a073dde144d5db47b39f488413",
        "1d0f7b29aa0169944d81d67772a34433692421a2478bdf863bf9ee6711453a3e"),
    "FlagTiles.Labels": (
        "879cdb404dfabf12f7ed8fec88c54771e3363c169872b0161aae56c67b0f923d",
        "a4a60fd0fab9f9d2a230cbc418e8ed673cf08f2b11c9bb337bc36499ddd1abad"),
    "FlagTiles.Bounds": (
        "cf4e136266a3d45695214a2e7229ce1260c09a7f04b9bc9085db1ec21b45a54b",
        "58387481dd5cbe10fd7eaaa032579f8a8a546198971a31ccbf551dbe961109d6"),
    "FlagTiles.Diameter": (
        "1bfb890db9cff90247d752417fabcd1f29a29ddb123ae1f2ee8b4128abbf09f6",
        "279e0c86c272db13d6ffd35bd89555d15b01bd4a6c447368d888aee2fe1bf02b"),
    "FlagTiles.Lists": (
        "115111f1c4a3ce6ef3d739190bf7e23121ba708ade530bedac9cfc7251794b3a",
        "d0d9d5eac54b18c4c54f3fecd0281719957c6a9d43082278977950dfee569332"),
    "FlagTiles.Diagonals": (
        "4add6b2020568a4425b788f0e8b4095a078eef75a832c6e6019bba2ca5fa3c94",
        "0678252c24759aac5d349d5ec2691700060123acd910db5b43cf409e7baed7c4"),
    "FlagTiles.Transport": (
        "b16af9a5e926986940ba8a5c44669ab91135f69a972c408bf2ca5fcc18cb31a4",
        "c16e186467ebd7a0b43abb7190a6afaf98df567249ae92af3ee235e0a089fc8c"),
    "FlagTiles.Counts": (
        "8df21900a44f74bf5ec35c1342c433d5152aadee456c5460936c61c65ab7cb50",
        "4ea0cbfc5d1b39a9f1c6b2234baca2d76be5751d3a03e6bfe1762bb0b6f89485"),
    "FlagTiles.Frames": (
        "259ae1023390df27bb503fc2180e9cb16721a454b6f6f0692c8023d594600887",
        "037fd2adc49cefeed78e1a9c09a45d65c2fa451a8629da5101fb319bc6491ce5"),
    "FlagTiles.Physical": (
        "90b69a1b1629319a532c468f5d79f7fd90742c26ff530edf46900a8e1645e96d",
        "3d33806623cbbf3e5373a83dd97f2f2883c7ca098ba90963dbd27d0ad246f094"),
    "FlagTiles.Charts": (
        "703e5d7d1ff1de46b3277ca8587fd131a9f2ede2788d7290a71f914c1d25375c",
        "c58c9b1b8be6aa5e58d0e57dfe74f6ec38223c327cf41a5063bbe2b6ceca8771"),
    "FlagTiles.Dyadic": (
        "881b4b2a08182a1cd07dcf975759f7f8f25e880099acc9d9749d4f4ce8aea257",
        "76f36bbbd532785fce13931242c61ecaa266e1cb1d21102cd9af8b0b6b3774bf"),
    "FlagTiles.Test": (
        "45d51e31581ec966ad726916dd2545c42185fa8ed8b0a1b3ac026d19fde190b7",
        "1c35bcc3021941aa549ad502e558f1aaeca198beb61c53c2eeb009e1880fd8dc"),
    "ChartMove.Projection": (
        "3b9f5fdd226acb2f404772326a74163acdc6af05eb7375f2665fa8b5443b7542",
        "d78df1de49499647963c57f9dcca1b74403a2308aec513d6b6fe1fa05d861532"),
    "ChartMove.Equation": (
        "f9a4ec8998eafa5495bee9264c375c319b1905eac4a1ac1b7c465d0abddc145d",
        "95e50bb6d522931d26b35d1aee3965ef3533bbfd62e79a3e73a83858c830fa10"),
    "ChartMove.Domain": (
        "9e4c50b61fd485be5cf095cafbfffa7486f64104f0a10a31299b10a87a01f4ed",
        "6dbcab601ab9d56d00266d2a010b06eca69d8c63c9a4a670e73d5e0b35f0b06f"),
    "ChartMove.Bounds": (
        "c3b32de376b4ee537c540b995e1416037f722f6721b9ac0204a32439bc284af8",
        "97c29c706a7446c79a4560174d1b94b45128b864ac816f75425bac4e019fced6"),
    "ChartMove.Shift": (
        "99fb78d63a17fdfabc4b2c74eb7887e606ea64c8ad786f9c623659aa32a2afa8",
        "1c9ea743d0fa7a7fc5cc98b8acb1424d47e2343d4186865a2f6266c4206834e5"),
    "ChartMove.Freeze": (
        "5e525c21be2a1a5620ba400d9007fddff3268b0140222b316cb1374df056b65a",
        "16fac34651942aed792ff3843262a3def91a1f67520326d255577faf6fc8fb53"),
    "ChartMove.Operators": (
        "4958a3b188b2915efe80ecfc5a3b4e580a229c3e180f9e1d18f8c6ed43e2bcab",
        "70b4834d8789cfb132b84802cf231b300583246da12a134ab80d447d5528518b"),
    "ChartMove.Regular": (
        "e208bf4df6424456d60cddaedd3d5391eb8f0209ba29b5f515ceabb64d74ec0a",
        "06bb3f0d7236ce3e4dc17d5195c11fb2b68838b39ef47af259390461fcc8c44a"),
    "ChartMove.Derivative": (
        "373cfee93cf736d99b2f3c1af96f0b854e2eaa9b43e8d3322468852429c52776",
        "c6b3539a29df33ba5d4ce6bca54038da4cffcbdeb73ff1171e8139b7f7d090f4"),
    "ChartMove.Diagonal": (
        "8eb05a40211a89c39fa250486ab08c6a28c1a4a5c08df2f00f24007cdab01b90",
        "99344bb9ff6a3128ad765c7466ea062aaad614c2d81bde6d7432f2fac23d1297"),
    "ChartMove.Lift": (
        "27105ade6d38f8f941185d677b10d168e372191b37de39b6c295fc94a1d60bf5",
        "93d932670e1f2aff19484fb6709af5ab722a5dd42a3de922920966b7003d95b3"),
    "ChartMove.Neighbor": (
        "8422bedd45e49549229626249c3fdbe32442bd80f3180005944ecb214d507160",
        "b9d23095c85723159cf8fe428d8dff5cc10f528be92e8b5675518d359f8550e8"),
    "ChartMove.Example": (
        "17f59f2efc9d96bf6f3f1b861f1ae2ceced658dab34b9630d92623492b264afc",
        "3dab83ca45a484072f32fdf5f687d4bc85fce5659464e1a103bfa40bca7f7d93"),
    "FlagTrials.Trials": (
        "d4172f55d8bdb0da44b5811f7a8d872a80c55b9eb8931ef07c1ff7ae3d674e4a",
        "f8dce2eb846b9693b0c50ef2fe9df865b785536aa78f610aa035196fd910ad57"),
    "FlagTrials.Rates": (
        "215977ea2512bca5680a76ceec3253dba0e62b46f13230b380ace7c877c21730",
        "5cd98e9cf0ca7a253af79af547cffaa4a80771a1c48e54ba512db4b94f4af9ad"),
    "FlagTrials.Visits": (
        "6d55d18d1af57e7c2d6aa5cacd29edc5ca6aa846cc5b352d55ab6be859a778ce",
        "a980f9a5ad15b510349a6d77dda0029640391310d55c6dcd73295871e1c7319a"),
    "FlagTrials.Tracking": (
        "03ae048e487dba8fef5c4f37088ad492cfc316ce0218a83a5825f15413339840",
        "6de217d1973b93fbbc2162c187e3ce16da3d4134304e7f1986b62deb97714970"),
    "FlagTrials.Counting": (
        "512d2f2e73ece8c133ac710b48ef42f4a63d637da45f5da1d671fa5ea8fdc0a3",
        "94bde5ed763ba4e8d1b11bf1b0f521509ca54a8b4c8546f41b64030256d13ebc"),
    "FlagTrials.Upper": (
        "7b3bcdff575486deef55eff5876af8b5a26bb4acdd588966f40048c6fa62f5e7",
        "f8cb9e14afc1c542bf7864f0b0c99a065e74aab4380cc91cf22d95b904144050"),
    "FlagTrials.Capacity": (
        "20ae79dc83e6463508de500885c5806dc59227c9052a4abc068eb5e904505f6b",
        "2c3604715c0eb95cbf804b055769d90ff28f2f4a295496f789550e4ed2d51e96"),
    "FlagTrials.Return": (
        "458d535d28ded096e584139d3db42f9df3d1590581a0ad9418105dce4ca83aab",
        "3ef0c0e5d9b6eac1723b2d5efed02d1c091dc591492bcc0ff38b710cf1935722"),
    "FlagTrials.Profile": (
        "77584ff7207bf48342eab69385ee77d90fcf532205b0c1289b39fbd802b93c0d",
        "b912fa67ffedfcdc83b54e6847a4acc25e9cde30b1f318bc9e77e4b2e9dd2f7a"),
    "FlagTrials.Products": (
        "729cb57f69f2bedd8390b67d158411c70f88e6c742794e8cb636b3b799a877a2",
        "f4a81f022b0b9e280625e3d2071d649adb43f323ec655a46e6d1783ca0fd0d25"),
    "FlagTrials.Stationary": (
        "c729c99e042ea7b6ad841099c5c90dfd69095cfd57df709dae3eb9e0876de4e3",
        "acfc44e4057c8cacc5c914593cba030d079bd49a4069942b29602254a29c9e5a"),
    "FlagTrials.Powers": (
        "f9a22f0d78abbb3c9071365fdd812af0c855e3cec4d0929c73afe65906ca3fd9",
        "e869abcfbf6a95dfc8495f127c9b46dc098b83a6ef699682197810b056850bff"),
    "FlagTrials.Polynomial": (
        "924541b9533cb78b6ceeee2da2cca0a87001902e671757fe6ae43179af3b5d1d",
        "ae473807ab86147580872e35f391cac5fa6c2879808fe410b8233b927f442c11"),
    "FlagTrials.Reports": (
        "c5bf41c858b837aff7c6a16b2133048e595bedc213ec476f01227acf2997e6a2",
        "b423595b7956e5a09bde33b131c1594f5f8e46a852b671d2d0a420854172fb74"),
    "FlagTrials.Uniform": (
        "2391626e9a0eec5f273383b74f8d7f66f8e7160f7b57fc3542c0680674770af3",
        "0badaf1d942b690ebf4f9eada55e0cc107f1c264d4dab83b24caa9142aed0933"),
    "FlagTrials.Law": (
        "ad57551187e866a794554deab4a5c4cfea8ea7a969708f00c7525dfeddedfcf8",
        "5415b3795b38c7a27d59cab2029d05382f6c59a4e01b570de46452950b2b9b23"),
    "FlagTrials.Application": (
        "0fd29765a108174b55d3da937db4890610c4cd2eb36f8799fb4b41d0a0610c46",
        "5b3b7dd6ec9899c062f8885030b87565ab5107dff6755311600a1135511ef718"),
    "FlagWindows.Decay": (
        "90085ddfc77ce672a2ea0dccef4bbc09729424d455071359644beabbf71a1a5c",
        "cf33db6080bf8d620d2dd75adb193bf0a5475d8b6540b4c41718013fbfef02a3"),
    "FlagWindows.Menus": (
        "4a12dc97ce26f1c0935736766f066a7b062937fd56dd784ad82db4d6f3cd1d15",
        "c018369ae20e7bbd4f89751f191d7b5255003d625e08809d5771d1e4006dc1bc"),
    "FlagWindows.Slack": (
        "62b4cfc7aa451811b184d034cbfa5ad950a25a94cbe848611dfd82310da16135",
        "7f0429d09d580325fb13930c938b7a53a0e448391f676ac56df14a42f5a2b3db"),
    "FlagWindows.Pricing": (
        "fe1a43c25832f2cc6630684828acc95a5eec5a2340dd3d316c11eb801cea8ccc",
        "19f4a535ce337fb0653b0762c80b19d5a0fb3def12d02f68b2cbf3b53a9b7049"),
    "FlagWindows.Budget": (
        "2b0d5a0f4301c7d5a99ec848e60e820056d84f4d1aedb1354fb70b66ffd8a70d",
        "6cc0775c683f53a29fe5a3dd0ebc83908c3fa7086a7894b10f9943f5d8273713"),
    "FlagWindows.Tests": (
        "f43ad853a276a787e9eef4a34af7d9f3449ce2172d48d5a45c1095949f02739a",
        "21cafe0faae8b515460b2acdf8394f1a675fd658552bb391840d3d270efd2a2e"),
    "FlagWindows.Control": (
        "8a14ad0550cd3cf97f8ed60fb342df2981c52066b3c9cf299af9bd5d274ef418",
        "fc666ed71b94a67b2fa8236ecfde3e0087c92d379baf8e24ae1eb66d5b73674d"),
    "FlagWindows.Rows": (
        "797b3dd9f1eb3e7b1c4c003ba1a97320a89a2465deebcb3be76ddfd07d2d554e",
        "70461a5e89c8e6e7c007d5f89a9fa81a19f6eeae9a37612845d2cdf7a5c461a5"),
    "FlagWindows.Transfer": (
        "684fe169ce0ae6f3024dff752f0e61a97fadf885ba31369ed797cc2657dd816a",
        "ef575eb3559bc6dddd684970baa800d921b96343c3a75c5db04b3fc42361afa9"),
    "FlagWindows.Matching": (
        "eac2b135da8b38e64418222107f6b1d9b0b96de3394c6dade72c203441c14c4c",
        "5eada0fd17c7d146beba9a1299882c4fb60c8052b42ba9ce02b8f773c3cac668"),
    "FlagWindows.Across": (
        "c08ea74b4febf2f7b7513635f72783d0df916fda8412c5ef55acce7c58cdc132",
        "ee622038f343b04e2637f44302f859b4df692147e9351bec121de5d79e412aa3"),
    "FlagWindows.Application": (
        "2efb1c3b9214c671cce3c4724fb008ad727bf097de38287f3f74bbf4e97d46ac",
        "e0db7e6579b263330540f47ccacb73e6731acf88aa6ce223bcbbb5057d0a9416"),
    "LocalTiles.Variation": (
        "fe136bf5a970cd5ee6b0ca69c5284c1338482841e2661378278664933225908f",
        "9f5e4a9dcd69a75d175766181f92b04c5e4de6c6aed7a8a282fcb041640e9d76"),
    "LocalTiles.Lists": (
        "1feea603de9a11a97b9227217865eb2be52f3e5b5220813bb8c36e3fc9543cf7",
        "ded170a41edf99e05973f8dbfe7412e8302cea79961ed64b94dd50d303e1112b"),
    "LocalTiles.Physical": (
        "6c1e58a799658e6ce23e7a846b849d4c91752521a0f0a901d7207fd9dc1aa995",
        "38ab829acfb80dc5398965bfa254311929c4a90ea4fec6d9abe44fd031e46931"),
    "LocalTiles.Coordinates": (
        "438f3d29c56a99e1a1a17faac862ab9e3c4726230dd762cec15f2f692141c217",
        "a224b0db9b8715d01ee2da3ac4ef4a2b08bcff8e3411c9c5dd9027168c179dec"),
    "LocalTiles.Anchor": (
        "052cededec523542989c39c1cd3e88bc36fa0f44c5f4e5c816a6d75588043865",
        "68622cd847af0ee6b29bf49ed165f4465ed50596a92d285be408ce8c6eca5db1"),
    "LocalTiles.Pattern": (
        "a88c48cdb372f87bf938301203b464944cc7395184e14d3bc69439f5733b6ad6",
        "ca617dce0d0943521a69b369da58247833509b745ba29672a04331ae06bbd117"),
    "LocalTiles.Representatives": (
        "cdf6f8f649f26ef7d90d118e3613e6d0c61f339249c2fc7f5b31468410310ad4",
        "a952788e1df0c0d1001c4742d9160507f7199aebda8ce70e19e808a42691b6a0"),
    "LocalTiles.Single": (
        "ff0de85b8503fb6e2e62e297d69e02a28c07a72d564dcb8788e3deb4db43ad4d",
        "f283b2b27300a56682cf08ccadd035345a5002a537ab8b7d4940ecb9013ec9c1"),
    "LocalTiles.Reconstruction": (
        "5281a546c71689d367239bee94072bf9a1e6086852c2cadb1d4ecdd034973353",
        "b685f4beabc267d21cea627fff59f030318c541ebe4e7c56affdad62dd444162"),
    "LocalTiles.Polynomial": (
        "f9cff77361f4dd9c2a4ed2dcde0fbc38a2b377596a75b6a3d06293edc8f56a14",
        "74b5817ade053d85bcbd21a468ffb861cb4eb01ebcaa4b249cd522acc1cd1a61"),
    "LocalTiles.Readings": (
        "c7cc2794476c21b7c5121ae7e219693d14a6bbaad8ce645781a3a351547f6a94",
        "a09f7118b1b4f16fa4d43f2a52eec77c755b76c91f5ca00645bb456149879a2b"),
    "LocalTiles.Scanning": (
        "48cbef1f491902aa79cd7897a1626c3bd0b46be3d63c60af75fbdc875111e205",
        "eda715e73cd112328c7fdb52f7a9cd93014df110cfec604b829f03924e5a445d"),
    "LocalTiles.Prices": (
        "d0eaa2174d39f9ba9b2efd9bd434422922e06415560a44de73e1d8b073d2aecf",
        "4adad825b38ac60cca4eec58fcee6c02caaf04eb94b80059b000351b76d489cf"),
    "LocalTiles.Margins": (
        "15bfed632040ab4f793fa0dfbbc6fa17ea534441e4e6cec26a790c71fbfd4ae9",
        "0b239c8040cd830bcf3894aa3e6f93e3e0d884ea0c541e2861442aac3df49fbd"),
    "LocalTiles.Application": (
        "72b80e8191757c8a74cd71369d9c717081136588760264b82e90f9c8aa227dbd",
        "e6e2e587c7db939f6f34184abc6458385f281ad12551104d533d2057e679ddff"),
}


def digest(data):
    return sha256(data).hexdigest()


def git(repo, *args):
    return sp.check_output(["git", "-C", repo, *args])


def packages(repo):
    toolchain = git(repo, "show", PIN + ":lean-toolchain").decode().strip()
    assert toolchain == "leanprover/lean4:v4.29.0"
    lock = json.loads(git(repo, "show", PIN + ":lake-manifest.json"))
    assert len(lock["packages"]) == 9
    deps = []
    for pkg in lock["packages"]:
        folder = repo / ".lake/packages" / pkg["name"]
        assert git(folder, "rev-parse", "HEAD").decode().strip() == pkg["rev"], folder
        assert not git(folder, "status", "--porcelain", "--untracked-files=no"), folder
        obj = folder / ".lake/build/lib/lean"
        if obj.is_dir():
            deps.append(obj.resolve(strict=True))
        print("DEPENDENCY", pkg["name"], pkg["rev"], obj.is_dir())
    return deps


def local_sources():
    return {".".join(f.relative_to(HERE).with_suffix("").parts): f.read_bytes()
            for f in HERE.rglob("*.lean")}


def imports(data):
    return re.findall(r"^import ([\w.]+)", data.decode(), re.M)


def relative(mod, ext):
    return Path(mod.replace(".", "/") + ext)


def inputs(data):
    modules = [n for n in imports(data["Routes"]) if not n.startswith("Lean.")]
    assert len(modules) == len(set(modules)) == 516
    assert {n for n in modules if not n.startswith("FieldTrials.")} == set(BASE)
    assert set(data) == set(modules) | {"Routes"}
    for name, (expected, _) in BASE.items():
        assert digest(data[name]) == expected, name
    source = {}
    for mod in [*modules, "Routes"]:
        src = data[mod]
        for dep in imports(src):
            assert dep.startswith(("Mathlib.", "Lean.")) or dep in source, (mod, dep)
        plain = re.sub(r'"[^"]*"|--[^\n]*|/-.*?-/', '', src.decode(), flags=re.S)
        assert not re.search(r"\b(?:axiom|unsafe|admit|sorry|native_decide)\b", plain), mod
        print("SOURCE", mod, digest(src))
        source[mod] = src
    return modules, source


def build(root, deps, modules, source, reuse):
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [root, *deps]))
    env["LEAN_NUM_THREADS"] = "2"
    env["TMPDIR"] = str(root)
    bindir = Path(sp.check_output(["lean", "--print-prefix"], cwd=root, env=env,
                                   text=True).strip()) / "bin"
    lean = bindir / "lean"
    version = sp.check_output([lean, "--version"], cwd=root, env=env, text=True).strip()
    assert "version 4.29.0," in version
    print(version, flush=True)

    def run(*args):
        sp.run(args, cwd=root, env=env, check=True)

    for mod, src in source.items():
        f = root / relative(mod, ".lean")
        f.parent.mkdir(exist_ok=True, parents=True)
        f.write_bytes(src)
        assert all(not (dep / relative(mod, ".olean")).exists() for dep in deps), mod
    flags = ["-j2", "-t0", "-DwarningAsError=true"]
    objects = {}
    earlier = set()
    for name in modules:
        out = relative(name, ".olean")
        if reuse and name in BASE:
            hits = [p / out for p in reuse if (p / out).is_file()]
            assert hits, name
            data = hits[0].read_bytes()
            assert digest(data) == BASE[name][1], name
            assert all(p.read_bytes() == data for p in hits[1:])
            (root / out).write_bytes(data)
            earlier.add(name)
            print("REUSE", name)
        else:
            run(lean, *flags, "-o", out, relative(name, ".lean"))
        objects[name] = digest((root / out).read_bytes())
        if name in earlier:
            assert BASE[name] == (digest(source[name]), objects[name]), name
        print("PAIR", name, digest(source[name]), objects[name], flush=True)
    run(lean, *flags, "Routes.lean")
    pending = [m for m in modules if m not in earlier]
    print("REPLAY", len(pending), flush=True)
    run(bindir / "leanchecker", "-v", *pending)
    for mod in modules:
        assert objects[mod] == digest((root / relative(mod, ".olean")).read_bytes())
    for mod, src in source.items():
        assert src == (root / relative(mod, ".lean")).read_bytes()


def main():
    if not __debug__:
        raise RuntimeError("Python assertions are required")
    os.environ["GIT_OPTIONAL_LOCKS"] = "0"
    repo = Path(sys.argv[1]).resolve(strict=True)
    deps = packages(repo)
    data = local_sources()
    modules, source = inputs(data)
    reuse = [Path(p).resolve(strict=True) for p in sys.argv[2:]]
    with TemporaryDirectory(prefix="fieldtests-products-") as tmp:
        build(Path(tmp), deps, modules, source, reuse)
    assert data == local_sources()
    print("PASS isolated build, source and object checks, declarations and kernel replay")


if __name__ == "__main__":
    main()
