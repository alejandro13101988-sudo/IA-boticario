import random
import time


def con_reintentos(funcion, intentos=3):
    """Si la descarga falla (por ejemplo Google responde 429), reintenta con pausa."""
    def envuelta(x):
        for n in range(intentos):
            r = funcion(x)
            if r is not None:
                return r
            if n < intentos - 1:
                time.sleep(5 + n * 8 + random.random() * 4)
        return None
    return envuelta
