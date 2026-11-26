# IA boticario

Bot de Telegram que avisa de las noticias de inteligencia artificial en cuanto salen.
Las fuentes se editan en `fuentes_ia.txt`. Se ejecuta con GitHub Actions (`ia.yml`),
disparado cada 5 minutos desde cron-job.org.

Secrets necesarios: `IA_BOT_TOKEN`, `IA_CHAT_ID` (y `IA_THREAD_ID` si el grupo usa temas).
